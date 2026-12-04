/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineGhostState -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# `DetB` specs & pure wire decomposition for `EncodeSessionRecord` combinators (lane L1e)

Untrusted. Proves deterministic Word-RAM specifications (`DetB`) for all clamped `RecOutSt` emitters
(`emitCByteReg`, `emitCLit*`, `emitCVar`, `emitCU32Fld`, `emitCI32Fld`, `emitCRaw32`,
`emitCFramedBytes`, `emitCPad`), scratch/constant helpers (`ldScr`, `stScr`, `maskMod64XACode`),
Stage-(c) raw stream copiers (`copyRaw256Code`, `copyNatCode`), and pure byte/bit-stream
decompositions of `e2eEncodeSessionRecord` and `EpochGhost.ofGhost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords natToBits instBitCodecList)
open _root_.ReductionDsl (bits partyToBool hdrT hdrOfV e2eRecordExtras e2eEncodeSessionRecord)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (PublicKey IdentityKey PrivateKey KeyPair ChainKey
  MessageKeyGenerator SenderChain ReceiverChain SessionState GhostState djbType)
open CryptoGames.HMAC (keyToBytes32)
open CryptoVerification.E2E (Bytes EpochGhost BinState lenField bytesField uint32Field msgField
  RecordExtras uint64FieldX int32FieldX optUint32FieldX encPendingPreKeyX encPendingKyberX
  encChainKey encMessageKey encSenderChain encReceiverChain encStateUnderExtras
  encodeRecordUnderExtras binStateOfUnderExtras kyberKey u8Vec ofU8 fitVec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb rdVal rdVal_lt rdVal_sb
  testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 rdCode wrCode copyLoop CopyInv copyLoop_det rd_det Keep fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_cons fl_append fl_length
  fl_take encode_eq_fl enc8_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (sb_blob_fl)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vbyte_succ vbyte_lt
  frame_lt frame_testBit_zero frame_testBit_succ)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length
  ite_true_det ite_false_det fits_64)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encodeList_eq_flatMap
  encode_privateKey_keyToBytesVec32 natBody encode_nat_eq_natBody)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (leb lebLen leb_lt128
  leb_ge128 lebLen_pos lebLen_step lebLen_u32 lebLen_u64 lebLen_mod64 sext32 sext32_lt u32Fld
  u32FldLen i32Fld i32FldLen lenFld bytesFld uint32Field_eq int32FieldX_eq optUint32FieldX_eq
  lenField_eq bytesField_eq msgField_some_eq sRem recCapBytes AppendSt17 appendSt17_goto RecOutSt
  recOutSt_goto KeepScr1 KeepScrAll recOut_bits_le ldScr stScr constByte const32 const768000
  maskMod64XACode emitField17Code emitField32Code rdKCode emitField17_det emitField32_det rdK_det
  sext32XACode sext32XA_det emitCByteWriteArm emitCByteReg emitCLit emitCLit2 emitCLit3 emitCLit4
  emitCVarStep emitCVarBody emitCVarLoop emitCVar emitCU32Fld emitCI32Fld emitCRaw32Body
  emitCRaw32Loop emitCRaw32 emitCFramedPrep emitCFramedBytes emitCPadBody emitCPadLoop emitCPad
  copyRaw256Body copyRaw256Loop copyRaw256Code natMask16 loadNatMask16 copyNatPre copyNatFastBody
  copyNatFastLoop copyNatTailProbe copyNatTailBody copyNatTailLoop copyNatCode)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs detParamWit
  execs_avoidRegs)

/-! ## 1. Arithmetic, LEB128 byte indexing, and scratch/constant `DetB` helpers -/

section Helpers

theorem leb_getElem_toNat :
    ∀ (n j : Nat) (hj : j < (leb n).length), ((leb n)[j]'hj).toNat = vbyte n j := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j hj
    by_cases hlt : n < 128
    · have hl : leb n = [BitVec.ofNat 8 n] := leb_lt128 hlt
      simp only [hl, List.length_singleton] at hj
      obtain rfl : j = 0 := by omega
      simp only [hl, List.getElem_cons_zero, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : n < 256), vbyte, Nat.pow_zero, Nat.div_one,
        Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      omega
    · have hge : 128 ≤ n := by omega
      have hl := leb_ge128 hge
      rcases j with _ | j'
      · simp only [hl, List.getElem_cons_zero, BitVec.toNat_ofNat, vbyte, Nat.pow_zero,
          Nat.div_one, Nat.zero_add, Nat.pow_one]
        have hq : 1 ≤ n / 128 := by omega
        have hr : n % 128 < 128 := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt (by omega : n % 128 + 128 < 256)]
        omega
      · simp only [hl, List.length_cons] at hj
        simp only [hl, List.getElem_cons_succ]
        rw [ih (n / 128) (Nat.div_lt_self (by omega) (by decide)) j' (by omega), vbyte_succ]

theorem leb_take_step {n j : Nat} (hj : j < lebLen n) :
    (leb n).take (j + 1) = (leb n).take j ++ [BitVec.ofNat 8 (vbyte n j)] := by
  have hj' : j < (leb n).length := hj
  rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [leb_getElem_toNat n j hj', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (vbyte_lt n j)]

theorem leb_div_pos : ∀ (j n : Nat), j + 1 < lebLen n → 1 ≤ n / 128 ^ (j + 1) := by
  intro j n hj
  by_contra h0
  have hz : n / 128 ^ (j + 1) = 0 := Nat.eq_zero_of_not_pos h0
  have hlt : n < 128 ^ (j + 1) := by
    have hd := Nat.div_add_mod n (128 ^ (j + 1))
    have hm := Nat.mod_lt n (show 0 < 128 ^ (j + 1) by positivity)
    rw [hz, Nat.mul_zero, Nat.zero_add] at hd
    omega
  have hle : lebLen n ≤ j + 1 := by
    have haux : ∀ (k m : Nat), 1 ≤ k → m < 128 ^ k → lebLen m ≤ k := by
      intro k
      induction k with
      | zero => intro _ hk _; omega
      | succ k ih =>
        intro m _ hm'
        by_cases h1 : m < 128
        · unfold lebLen; rw [leb_lt128 h1]; simp
        · rw [lebLen_step (by omega)]
          rcases k with _ | k'
          · simp only [Nat.zero_add, Nat.pow_one] at hm'; omega
          · have hm'' : m / 128 < 128 ^ (k' + 1) := by rw [Nat.pow_succ'] at hm'; omega
            have := ih (m / 128) (by omega) hm''
            omega
    exact haux (j + 1) n (by omega) hlt
  omega

theorem leb_div_end (n : Nat) : n / 128 ^ lebLen n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 128
    · have : lebLen n = 1 := by unfold lebLen; rw [leb_lt128 hlt]; rfl
      rw [this, Nat.pow_one]; exact Nat.div_eq_of_lt hlt
    · rw [lebLen_step (by omega), Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (n / 128) (Nat.div_lt_self (by omega) (by decide))

theorem recOut_fits_step {w hp : Nat} (hw : 64 ≤ w) (hfh : Fits w (hp + 108020))
    (isB : Bool) (xs : List (BitVec 8)) (k : Nat) (hk : k ≤ 9) :
    Fits w ((isB :: fl (xs.take recCapBytes)).length + k) ∧
    Fits w (hp + 17 + (isB :: fl (xs.take recCapBytes)).length / w + 1) := by
  have hlen := recOut_bits_le isB xs
  refine ⟨fits_64 hw (by omega), fits_mono hfh ?_⟩
  have hdiv : (isB :: fl (xs.take recCapBytes)).length / w ≤ 6912001 / 64 :=
    le_trans (Nat.div_le_div_right hlen) (Nat.div_le_div_left hw (by decide))
  omega

theorem take_append_one_of_lt {α : Type} (xs : List α) (x : α) {C : Nat} (h : xs.length < C) :
    (xs ++ [x]).take C = xs.take C ++ [x] := by
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)]

theorem take_append_of_ge {α : Type} (xs ys : List α) {C : Nat} (h : C ≤ xs.length) :
    (xs ++ ys).take C = xs.take C := by
  rw [List.take_append_of_le_length h]

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore (AvoidRegs execs_avoidRegs detParamWit)

theorem ldScr_det (o s : Nat) (d : Fin numRegs) (hb : BlockAt p o (ldScr s d))
    (hp : Nat) (hw : 64 ≤ w) (hs : s ≤ 15) (_hd : d ≠ u5) (hfh : Fits w (hp + 15)) :
    DetB (spec := spec) w M p o 3
      (fun c => c.data.regs regHp = hp)
      (execs (ldScr s d))
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = c.data.mem (hp + s) ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i)
      3 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) (ldScr s d) o hb).mono'
    (fun _ hc => by det_simp [ldScr, hc]; exact ⟨fits_64 hw (by omega), fits_mono hfh (by omega)⟩)
    (fun _ _ hc _ => ⟨by simp [ldScr], rfl,
      by det_simp [ldScr, hc], fun i hid hi5 => by det_simp [ldScr, hid, hi5]⟩) le_rfl

theorem stScr_det (o s : Nat) (src : Fin numRegs) (hb : BlockAt p o (stScr s src))
    (hp : Nat) (hw : 64 ≤ w) (hs : s ≤ 15) (hsrc : src ≠ u5) (hfh : Fits w (hp + 15)) :
    DetB (spec := spec) w M p o 3
      (fun c => c.data.regs regHp = hp)
      (execs (stScr s src))
      (fun c c' => c'.queries = c.queries ∧
        c'.data.mem = Function.update c.data.mem (hp + s) (c.data.regs src) ∧
        ∀ i : Fin numRegs, i ≠ u5 → c'.data.regs i = c.data.regs i)
      3 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) (stScr s src) o hb).mono'
    (fun _ hc => by det_simp [stScr, hc]; exact ⟨fits_64 hw (by omega), fits_mono hfh (by omega)⟩)
    (fun _ _ hc _ => ⟨by simp [stScr],
      by det_simp [stScr, hsrc, hsrc.symm, hc], fun i hi5 => by det_simp [stScr, hi5]⟩) le_rfl

theorem constByte_det (o : Nat) (d : Fin numRegs) (b : BitVec 8)
    (hb : BlockAt p o (constByte d b)) (hw : 64 ≤ w) (hd : d ≠ u5) :
    DetB (spec := spec) w M p o 5 (fun _ => True) (execs (constByte d b))
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = b.toNat ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i)
      5 := by
  have hlt : b.toNat < 256 := b.isLt
  have hsh : (b.toNat / 16) <<< 4 = (b.toNat / 16) * 16 := Nat.shiftLeft_eq _ _
  refine (det_straight (spec := spec) (w := w) (M := M) (p := p) (constByte d b) o hb).mono'
    (fun _ _ => by det_simp [constByte, hd, hd.symm]; and_intros <;> exact fits_64 hw (by omega))
    (fun _ _ _ _ => ⟨by simp [constByte], rfl,
      by det_simp [constByte, hd, hd.symm]; rw [hsh]; omega,
      fun i hid hi5 => by det_simp [constByte, hid, hi5]⟩) le_rfl

theorem const768000_det (o : Nat) (d : Fin numRegs) (hb : BlockAt p o (const768000 d))
    (hw : 64 ≤ w) (hd : d ≠ u5) :
    DetB (spec := spec) w M p o 9 (fun _ => True) (execs (const768000 d))
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = recCapBytes ∧
        ∀ i : Fin numRegs, i ≠ d → i ≠ u5 → c'.data.regs i = c.data.regs i)
      9 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) (const768000 d) o hb).mono'
    (fun _ _ => by det_simp [const768000, hd, hd.symm]; and_intros <;> exact fits_64 hw (by decide))
    (fun _ _ _ _ => ⟨by simp [const768000], rfl,
      by det_simp [const768000, hd, hd.symm, recCapBytes],
      fun i hid hi5 => by det_simp [const768000, hid, hi5]⟩) le_rfl

theorem maskMod64XA_det (o : Nat) (hb : BlockAt p o maskMod64XACode) (hw : 64 ≤ w) :
    DetB (spec := spec) w M p o 9 (fun _ => True) (execs maskMod64XACode)
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs xA = c.data.regs xA % 2 ^ 64 ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xA → c'.data.regs i = c.data.regs i)
      9 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) maskMod64XACode o hb).mono'
    (fun _ _ => by
      have hm : (1 : Nat) <<< 63 + ((1 : Nat) <<< 63 - 1) = 2 ^ 64 - 1 := by decide
      det_simp [maskMod64XACode, show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) - 1 = 63 from rfl]
      and_intros <;> first | exact fits_64 hw (by decide) | exact fits_64 hw (lt_of_le_of_lt Nat.and_le_right (by rw [hm]; decide)))
    (fun _ _ _ _ => ⟨by simp [maskMod64XACode], rfl,
      by det_simp [maskMod64XACode, show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) - 1 = 63 from rfl]
         rw [show (1 : Nat) <<< 63 + ((1 : Nat) <<< 63 - 1) = 2 ^ 64 - 1 by decide, and_two_pow_sub_one],
      fun i hi hne => by
        have h13 : i ≠ u3 := fun h => by subst h; simp at hi
        have h14 : i ≠ u4 := fun h => by subst h; simp at hi
        have h15 : i ≠ u5 := fun h => by subst h; simp at hi
        det_simp [maskMod64XACode, hne, h13, h14, h15]⟩) le_rfl

end Helpers

/-! ## 2. `DetB` specs for clamped `RecOutSt` emitters -/

section ClampedEmitterSpecs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem appendSt17_tr {w fp hp q0 : Nat} {m0 : Nat → Nat} {out : List Bool}
    {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 out c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hR : ∀ i : Fin numRegs, i ∈ [regFp, regHp, xW, xMask, xB, xD, xP] →
      c'.data.regs i = c.data.regs i) : AppendSt17 w fp hp m0 q0 out c' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hA
  exact ⟨hq.trans h0, (hR regFp (by decide)).trans h1, (hR regHp (by decide)).trans h2,
    (hR xW (by decide)).trans h3, (hR xMask (by decide)).trans h4, (hR xB (by decide)).trans h5,
    (hR xD (by decide)).trans h6, (hR xP (by decide)).trans h7,
    fun x hx => (congrFun hm x).trans (h8 x hx),
    fun i hi => by unfold sb; rw [hm]; exact h9 i hi, by rw [hm]; exact h10⟩

theorem appReg_lt11 {i : Fin numRegs}
    (hi : i ∈ [regFp, regHp, xW, xMask, xB, xD, xP]) : i.val < 11 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem appendSt17_keep {w fp hp q0 : Nat} {m0 : Nat → Nat} {out : List Bool}
    {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 out c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem) (hK : Keep c c') :
    AppendSt17 w fp hp m0 q0 out c' :=
  appendSt17_tr hA hq hm (fun i hi => hK i (appReg_lt11 hi))

theorem appendSt17_keep1 {w fp hp q0 : Nat} {m0 : Nat → Nat} {out : List Bool}
    {r : Fin numRegs} {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 out c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hr : r ∉ [regFp, regHp, xW, xMask, xB, xD, xP])
    (hK : ∀ i : Fin numRegs, i.val < 11 → i ≠ r → c'.data.regs i = c.data.regs i) :
    AppendSt17 w fp hp m0 q0 out c' :=
  appendSt17_tr hA hq hm (fun i hi => hK i (appReg_lt11 hi) (fun h => hr (h ▸ hi)))

theorem appendSt17_keep2 {w fp hp q0 : Nat} {m0 : Nat → Nat} {out : List Bool}
    {r1 r2 : Fin numRegs} {c c' : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 out c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hr1 : r1 ∉ [regFp, regHp, xW, xMask, xB, xD, xP])
    (hr2 : r2 ∉ [regFp, regHp, xW, xMask, xB, xD, xP])
    (hK : ∀ i : Fin numRegs, i.val < 11 → i ≠ r1 → i ≠ r2 → c'.data.regs i = c.data.regs i) :
    AppendSt17 w fp hp m0 q0 out c' :=
  appendSt17_tr hA hq hm (fun i hi =>
    hK i (appReg_lt11 hi) (fun h => hr1 (h ▸ hi)) (fun h => hr2 (h ▸ hi)))

theorem recOutSt_tr {w fp hp q0 : Nat} {m0 : Nat → Nat} {isB : Bool} {xs : List (BitVec 8)}
    {c c' : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hq : c'.queries = c.queries) (hm : c'.data.mem = c.data.mem)
    (hReg : ∀ i : Fin numRegs, i ∈ [regFp, regHp, xW, xMask, xB, xD, xP] →
      c'.data.regs i = c.data.regs i) : RecOutSt w fp hp m0 q0 isB xs c' :=
  ⟨appendSt17_tr hR.1 hq hm hReg, (congrFun hm (hp + sRem)).trans hR.2⟩

private theorem app17_avoid {w fp hp q0 : Nat} {m0 : Nat → Nat} {out : List Bool}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs} (hA : AppendSt17 w fp hp m0 q0 out c)
    (hav : AvoidRegs [regFp, regHp, xW, xMask, xB, xD, xP] code = true)
    (hm : (execs code c).data.mem = c.data.mem := by rfl) :
    AppendSt17 w fp hp m0 q0 out (execs code c) :=
  appendSt17_tr hA (execs_queries _ _) hm (execs_avoidRegs _ _ _ hav)

private theorem recOut_avoid {w fp hp q0 : Nat} {m0 : Nat → Nat} {isB : Bool} {xs : List (BitVec 8)}
    {code : List (RAMInstr numRegs)} {c : RAMCfg numRegs} (hR : RecOutSt w fp hp m0 q0 isB xs c)
    (hav : AvoidRegs [regFp, regHp, xW, xMask, xB, xD, xP] code = true)
    (hm : (execs code c).data.mem = c.data.mem := by rfl) :
    RecOutSt w fp hp m0 q0 isB xs (execs code c) :=
  recOutSt_tr hR (execs_queries _ _) hm (execs_avoidRegs _ _ _ hav)

theorem det_param_ex {α : Type} {o l T : Nat} {P : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} (key : RAMCfg numRegs → α)
    (P' : α → RAMCfg numRegs → Prop) (hP : ∀ c, P c → P' (key c) c)
    (h : ∀ a, ∃ g, DetB (spec := spec) w M p o l (P' a) g Q T) :
    ∃ g, DetB (spec := spec) w M p o l P g Q T :=
  det_param P key P' Q hP (fun a => let ⟨g, hg⟩ := h a; ⟨g, hg.mono' (fun _ h => h) (fun _ _ _ hq _ => hq) le_rfl⟩)

theorem det_seq_ex {o l1 l2 l T1 T2 T : Nat}
    {P1 P2 : RAMCfg numRegs → Prop} {Q1 Q2 Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h1 : ∃ g1, DetB (spec := spec) w M p o l1 P1 g1 Q1 T1)
    (h2 : ∃ g2, DetB (spec := spec) w M p (o + l1) l2 P2 g2 Q2 T2)
    (hl : l1 + l2 = l) (ht : T1 + T2 ≤ T)
    (h12 : ∀ c c1, P1 c → Q1 c c1 → P2 c1)
    (hQ : ∀ c c1 c2, P1 c → Q1 c c1 → Q2 c1 c2 → Q c c2) :
    ∃ g, DetB (spec := spec) w M p o l P1 g Q T := by
  obtain ⟨g1, hg1⟩ := h1; obtain ⟨g2, hg2⟩ := h2
  exact ⟨_, (DetB.len_eq (len' := l)
    (det_seq hg1 hg2 (fun c _ hc hq1 => h12 c (g1 c) hc hq1)) hl).mono'
    (fun _ h => h) (fun c _ hc ⟨hq1, hq2⟩ => hQ c (g1 c) (g2 (g1 c)) hc hq1 hq2) ht⟩

theorem det_ite_both {o lE lT l T : Nat} {cond : RAMCond numRegs}
    {armE armT : List (RAMInstr numRegs)} {Mid Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cond armE armT o))
    (hlE : armE.length = lE) (hlT : armT.length = lT) (hl : lE + lT + 2 = l)
    (hgotoM : ∀ c pc', Mid c → Mid (goto c pc'))
    (hgotoP : ∀ c pc', Post c → Post (goto c pc'))
    (bcond : Bool) (hcond : ∀ c, Mid c → condHolds c cond = bcond)
    (hT : bcond = true → BlockAt p (o + lE + 2) armT →
      ∃ gT, DetB (spec := spec) w M p (o + lE + 2) lT Mid gT (fun _ c' => Post c') (T - 2))
    (hE : bcond = false → BlockAt p (o + 1) armE →
      ∃ gE, DetB (spec := spec) w M p (o + 1) lE Mid gE (fun _ c' => Post c') (T - 2))
    (hT2 : 2 ≤ T) :
    ∃ g, DetB (spec := spec) w M p o l Mid g (fun _ c' => Post c') T := by
  have hb' : BlockAt p o ([.branch cond (o + armE.length + 2)] ++
      (armE ++ ([.jump (o + (armE.length + 2 + armT.length))] ++ armT))) := hb
  cases hbcond : bcond
  · obtain ⟨gE, hgE⟩ := hE hbcond hb'.right.left
    obtain ⟨gI, hgI⟩ := ite_false_det (spec := spec) (M := M) cond armE armT o hb (Pre := Mid)
      (fun c pc' h => hgotoP c pc' h) (DetB.len_eq (len' := armE.length) hgE hlE.symm)
      (fun c _ hc => (hcond c hc).trans hbcond) (fun c _ hc => hgotoM c _ hc)
    exact ⟨gI, (DetB.len_eq (len' := l) hgI (by simp only [hlE, hlT]; omega)).mono'
      (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩
  · have hbT : BlockAt p (o + lE + 2) armT := by
      have h := hb'.right.right.right
      simp only [List.length_singleton, hlE] at h
      rwa [show o + 1 + lE + 1 = o + lE + 2 by omega] at h
    obtain ⟨gT, hgT⟩ := hT hbcond hbT
    have hgT' : DetB (spec := spec) w M p (o + armE.length + 2) armT.length Mid gT
        (fun _ c' => Post c') (T - 2) := by
      rw [hlE, hlT]; exact hgT
    obtain ⟨gI, hgI⟩ := ite_true_det (spec := spec) (M := M) cond armE armT o hb (Pre := Mid)
      hgT' (fun c _ hc => (hcond c hc).trans hbcond) (fun c _ hc => hgotoM c _ hc)
    exact ⟨gI, (DetB.len_eq (len' := l) hgI (by simp only [hlE, hlT]; omega)).mono'
      (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

theorem det_ite_empty_true {o lE l T : Nat} {cond : RAMCond numRegs}
    {armE : List (RAMInstr numRegs)} {Mid Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cond armE [] o))
    (hlE : armE.length = lE) (hl : lE + 2 = l)
    (hgotoM : ∀ c pc', Mid c → Mid (goto c pc'))
    (hgotoP : ∀ c pc', Post c → Post (goto c pc'))
    (bcond : Bool) (hcond : ∀ c, Mid c → condHolds c cond = bcond)
    (hT : bcond = true → ∀ c, Mid c → Post c)
    (hE : bcond = false → BlockAt p (o + 1) armE →
      ∃ gE, DetB (spec := spec) w M p (o + 1) lE Mid gE (fun _ c' => Post c') (T - 2))
    (hT2 : 2 ≤ T) :
    ∃ g, DetB (spec := spec) w M p o l Mid g (fun _ c' => Post c') T :=
  det_ite_both hb hlE rfl (by omega) hgotoM hgotoP bcond hcond
    (fun ht hbT => ⟨execs [], (det_straight (spec := spec) (w := w) (M := M) (p := p) [] _ hbT).mono'
      (fun _ _ => trivial) (fun c _ hc _ => hT ht c hc) (by simp)⟩)
    hE hT2

theorem loopTimeVar_const (T : Nat) :
    ∀ n, InlineGhostState.loopTimeVar (fun _ => T) n = (T + 2) * n + 1
  | 0 => rfl
  | m + 1 => by simp only [InlineGhostState.loopTimeVar, loopTimeVar_const T m, Nat.mul_succ]; omega

theorem det_while_loop {oL L T N : Nat} {cond : RAMCond numRegs}
    {body : List (RAMInstr numRegs)} {Inv : Nat → RAMCfg numRegs → Prop}
    (hb : BlockAt p oL (.branch cond (oL + L + 2) :: (body ++ [.jump oL])))
    (hlen : body.length = L)
    (hle : ∀ k c, Inv k c → k ≤ N)
    (hgoto : ∀ k c pc', Inv k c → Inv k (goto c pc'))
    (hdone : ∀ c, Inv 0 c → condHolds c cond = true)
    (hcont : ∀ k c, k + 1 ≤ N → Inv (k + 1) c → condHolds c cond = false)
    (hbody : ∀ k, k + 1 ≤ N → BlockAt p (oL + 1) body →
      ∃ gB, DetB (spec := spec) w M p (oL + 1) L (Inv (k + 1)) gB (fun _ c' => Inv k c') T) :
    ∃ gL, DetB (spec := spec) w M p oL (L + 2) (Inv N) gL (fun _ c' => Inv 0 c')
      ((T + 2) * N + 1) := by
  have hb' : BlockAt p oL ([.branch cond (oL + L + 2)] ++ (body ++ [.jump oL])) := hb
  have hbr : p[oL]? = some (.branch cond (oL + L + 2)) := hb'.left.singleton
  have hbB : BlockAt p (oL + 1) body := hb'.right.left
  have hj : p[oL + 1 + L]? = some (.jump oL) := by
    have h := hb'.right.right.singleton
    simp only [List.length_singleton, hlen] at h; exact h
  obtain ⟨gL, hgL⟩ := InlineGhostState.det_loop_var (spec := spec) (w := w) (M := M) (p := p)
    cond Inv (fun _ => T) hbr hj (fun k c pc' hI => hgoto k c pc' hI)
    (fun c _ hI => hdone c hI) (fun k c _ hI => hcont k c (hle (k + 1) c hI) hI)
    (fun k => if hk : k + 1 ≤ N then hbody k hk hbB else
      ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) (oL + 1) L T id
        (fun _ _ => True)).mono' (fun c hc => hk (hle _ c hc))
        (fun c _ hc _ => (hk (hle _ c hc)).elim) le_rfl⟩)
    N
  exact ⟨gL, hgL.mono' (fun _ h => h) (fun _ _ _ h => h) (by rw [loopTimeVar_const])⟩

theorem det_const_u4_zero (o : Nat) (hb : BlockAt p o [.const u4 0]) (hw : 64 ≤ w) :
    DetB (spec := spec) w M p o 1 (fun _ => True) (execs [.const u4 0])
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = c.data.regs u3 ∧ c'.data.regs u4 = 0) 1 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
    (fun _ _ _ _ => ⟨rfl, rfl, fun i hi => by
      have h14 : i ≠ u4 := fun h => by subst h; simp at hi
      det_simp [h14], rfl, rfl⟩) le_rfl

theorem det_copy_rec (o : Nat) (d s : Fin numRegs) (hb : BlockAt p o [.copy d s])
    (hd : d ∉ [regFp, regHp, xW, xMask, xB, xD, xP]) :
    DetB (spec := spec) w M p o 1 (fun _ => True) (execs [.copy d s])
      (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs d = c.data.regs s ∧
        ∀ i : Fin numRegs, i ≠ d → c'.data.regs i = c.data.regs i) 1 := by
  have _ := hd
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb).mono'
    (fun _ _ => ⟨trivial, trivial⟩)
    (fun _ _ _ _ => ⟨rfl, rfl, by det_simp [], fun i hi => by det_simp [hi]⟩) le_rfl

theorem emitCByteReg_det (o : Nat) (hb : BlockAt p o (emitCByteReg o))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8)) (b : BitVec 8)
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 25
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xE = b.toNat)
      g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ [b]) c' ∧
        KeepScr1 hp c c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xE = b.toNat ∧ c'.data.regs xF = c.data.regs xF)
      27 := by
  refine det_param_ex (fun c => (c.data.mem, c.data.regs xA, c.data.regs xS, c.data.regs xF))
    (fun ⟨mc, rA, rS, rF⟩ c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xE = b.toNat) ∧
      c.data.mem = mc ∧ c.data.regs xA = rA ∧ c.data.regs xS = rS ∧ c.data.regs xF = rF)
    (fun _ hc => ⟨hc, rfl, rfl, rfl, rfl⟩) (fun ⟨mc, rA, rS, rF⟩ => ?_)
  set rem := recCapBytes - xs.length
  let Pre : RAMCfg numRegs → Prop := fun c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xE = b.toNat) ∧
    c.data.mem = mc ∧ c.data.regs xA = rA ∧ c.data.regs xS = rS ∧ c.data.regs xF = rF
  let Mid : RAMCfg numRegs → Prop := fun c =>
    RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xE = b.toNat ∧ c.data.regs u1 = rem ∧ c.data.regs u4 = 0 ∧
    c.data.mem = mc ∧ c.data.regs xA = rA ∧ c.data.regs xS = rS ∧ c.data.regs xF = rF
  let Post : RAMCfg numRegs → Prop := fun c' =>
    RecOutSt w fp hp m0 q0 isB (xs ++ [b]) c' ∧
    (∀ k, 1 ≤ k → k < 16 → c'.data.mem (hp + k) = mc (hp + k)) ∧
    c'.data.regs xA = rA ∧ c'.data.regs xS = rS ∧ c'.data.regs xE = b.toNat ∧ c'.data.regs xF = rF
  have hPre : DetB (spec := spec) w M p o 2 Pre (execs [.load u1 regHp, .const u4 0]) (fun _ c' => Mid c') 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ ⟨⟨hR, _⟩, _⟩ => by det_simp [hR.1.2.2.1]; exact fits_64 hw (by decide))
      (fun c _ ⟨⟨hR, hxE⟩, hmc, hrA, hrS, hrF⟩ _ =>
        ⟨recOut_avoid hR (by decide), hxE, by det_simp [hR.1.2.2.1, show c.data.mem hp = rem by simpa [sRem] using hR.2],
          rfl, hmc, hrA, hrS, hrF⟩) le_rfl
  have hIte := det_ite_empty_true (spec := spec) (M := M) (lE := 21) (l := 23) (T := 23)
    (Mid := Mid) (Post := Post) hb.right rfl rfl
    (fun _ _ h => ⟨recOutSt_goto _ h.1, h.2⟩) (fun _ _ h => ⟨recOutSt_goto _ h.1, h.2⟩)
    (decide (rem = 0)) (fun _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2.1])
    (fun ht _ ⟨⟨hA, hrem⟩, hxE, _, _, hmc, hrA, hrS, hrF⟩ => by
      have hge : recCapBytes ≤ xs.length := by simp at ht; omega
      have hrem' : recCapBytes - (xs ++ [b]).length = recCapBytes - xs.length := by simp; omega
      exact ⟨⟨by simpa [take_append_of_ge xs [b] hge] using hA, by rw [hrem']; exact hrem⟩,
        fun k _ _ => congrFun hmc (hp + k), hrA, hrS, hxE, hrF⟩)
    (fun hf hbE => by
      have hlt : xs.length < recCapBytes := by simp at hf; omega
      have ⟨hfP, hfd⟩ := recOut_fits_step hw hfh isB xs 9 le_rfl
      have hb_lt : b.toNat < 256 := b.isLt
      have hE0 : DetB (spec := spec) w M p (o + 3) 5 Mid
          (execs [.const u4 1, .bin .sub u1 u1 u4, .store regHp u1, .bin .add u3 xE xE, .bin .add u3 u3 u4])
          (fun _ c' => (AppendSt17 w fp hp m0 q0 (isB :: fl (xs.take recCapBytes)) c' ∧ c'.data.regs u3 = 2 * b.toNat + 1) ∧
            c'.data.mem (hp + sRem) = recCapBytes - (xs ++ [b]).length ∧
            (∀ k, 1 ≤ k → k < 16 → c'.data.mem (hp + k) = mc (hp + k)) ∧
            c'.data.regs xA = rA ∧ c'.data.regs xS = rS ∧ c'.data.regs xE = b.toNat ∧ c'.data.regs xF = rF) 5 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 3) hbE.left).mono'
          (fun _ ⟨⟨hA, _⟩, hxE, hu1, _⟩ => by
            have hrem_le : rem ≤ recCapBytes := Nat.sub_le _ _
            det_simp [hA.2.2.1, hxE, hu1]
            and_intros <;> exact fits_64 hw (by dsimp [recCapBytes] at hrem_le; omega))
          (fun c _ ⟨⟨hA, _⟩, hxE, hu1, _, hmc, hrA, hrS, hrF⟩ _ => by
            obtain ⟨hq, hFp, hHp, hW, hM, hB, hD, hP, hlow, hbits, hinv⟩ := hA
            have hm_upd : (execs [.const u4 1, .bin .sub u1 u1 u4, .store regHp u1,
                .bin .add u3 xE xE, .bin .add u3 u3 u4] c).data.mem = Function.update mc hp (rem - 1) := by
              det_simp [hHp, hu1, hmc]
            refine ⟨⟨⟨by simp [hq], hFp, hHp, hW, hM, hB, hD, hP,
              fun x hx => by rw [hm_upd, Function.update_of_ne (by omega), ← hmc]; exact hlow x hx,
              fun i hi => by unfold sb; rw [hm_upd, Function.update_of_ne (by generalize i / w = q; omega), ← hmc]; exact hbits i hi,
              by rw [hm_upd, Function.update_of_ne (by generalize (isB :: fl (xs.take recCapBytes)).length / w = q; omega), ← hmc]; exact hinv⟩,
              by det_simp [hxE]; omega⟩,
              by rw [hm_upd]; simp only [sRem, Nat.add_zero, Function.update_self, List.length_append, List.length_singleton]; omega,
              fun k hk1 _ => by rw [hm_upd, Function.update_of_ne (by omega)], hrA, hrS, hxE, hrF⟩) le_rfl
      have hchunk_bits : ∀ t (ht : t < 9),
          (2 * b.toNat + 1).testBit t = (true :: BitCodec.encode b)[t]'(by rw [List.length_cons, enc8_length]; exact ht) := fun t ht => by
        rcases t with _ | t'
        · simp
        · rw [frame_testBit_succ]; simp only [List.getElem_cons_succ, BitCodec.encode, List.getElem_ofFn]; rfl
      have hE1 := emitField17_det (spec := spec) (M := M) (o + 8) 9 hbE.right fp hp (2 * b.toNat + 1)
        m0 q0 (isB :: fl (xs.take recCapBytes)) (true :: BitCodec.encode b) hw (by omega) le_rfl
        (frame_lt _ hb_lt) (by rw [List.length_cons, enc8_length]) hchunk_bits hfP hfd
      exact det_seq_ex ⟨_, hE0⟩ ⟨_, hE1⟩ rfl (by omega) (fun _ _ _ h => h.1)
        (fun _ _ _ _ ⟨_, hrem', hscr0, hA0, hS0, hE0', hF0⟩ ⟨hApp', hlow17, hK17⟩ => by
          have hfl : isB :: fl ((xs ++ [b]).take recCapBytes) =
              (isB :: fl (xs.take recCapBytes)) ++ (true :: BitCodec.encode b) := by
            rw [take_append_one_of_lt xs b hlt, fl_append, fl_cons, fl_nil, List.append_nil, List.cons_append]
          exact ⟨⟨by rwa [hfl], (hlow17 (hp + sRem) (by dsimp [sRem]; omega)).trans hrem'⟩,
            fun k hk1 hk16 => (hlow17 (hp + k) (by omega)).trans (hscr0 k hk1 hk16),
            (hK17 xA (by decide) (by decide)).trans hA0, (hK17 xS (by decide) (by decide)).trans hS0,
            (hK17 xE (by decide) (by decide)).trans hE0', (hK17 xF (by decide) (by decide)).trans hF0⟩)) (by decide)
  exact det_seq_ex ⟨_, hPre⟩ hIte rfl (by omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hmc, hrA, hrS, hrF⟩ _ ⟨hR', hscr, hA', hS', hE', hF'⟩ => by
      subst hmc hrA hrS hrF; exact ⟨hR', hscr, hA', hS', hE', hF'⟩)

theorem emitCLit_det (b : BitVec 8) (o : Nat) (hb : BlockAt p o (emitCLit b o))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 30
      (RecOutSt w fp hp m0 q0 isB xs) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ [b]) c' ∧
        KeepScr1 hp c c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xF = c.data.regs xF)
      32 :=
  det_seq_ex
    ⟨_, (constByte_det (spec := spec) (M := M) o xE b hb.left hw (by decide)).mono'
      (Pre' := RecOutSt w fp hp m0 q0 isB xs)
      (Q' := fun c c' => (RecOutSt w fp hp m0 q0 isB xs c' ∧ c'.data.regs xE = b.toNat) ∧
        c'.data.mem = c.data.mem ∧ c'.data.regs xA = c.data.regs xA ∧
        c'.data.regs xS = c.data.regs xS ∧ c'.data.regs xF = c.data.regs xF)
      (fun _ _ => trivial)
      (fun _ _ hR ⟨hq, hm, hxE, hK⟩ => ⟨⟨recOutSt_tr hR hq hm (fun i hi =>
          hK i (fun h => by subst h; simp +decide at hi) (fun h => by subst h; simp +decide at hi)), hxE⟩,
        hm, hK xA (by decide) (by decide), hK xS (by decide) (by decide), hK xF (by decide) (by decide)⟩)
      le_rfl⟩
    (emitCByteReg_det (spec := spec) (M := M) (o + 5) hb.right fp hp m0 q0 isB xs b hw hfh)
    rfl le_rfl (fun _ _ _ h => h.1)
    (fun _ _ _ _ ⟨_, hm0, hA0, hS0, hF0⟩ ⟨hR1, hscr1, hA1, hS1, _, hF1⟩ =>
      ⟨hR1, fun k hk1 hk16 => (hscr1 k hk1 hk16).trans (congrFun hm0 (hp + k)),
        hA1.trans hA0, hS1.trans hS0, hF1.trans hF0⟩)

private theorem emitCLit_seq {o l1 l2 l T1 T2 T : Nat} {fp hp q0 : Nat} {m0 : Nat → Nat}
    {isB : Bool} {xs b1 b2 : List (BitVec 8)}
    (h1 : ∃ g, DetB (spec := spec) w M p o l1 (RecOutSt w fp hp m0 q0 isB xs) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ b1) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧ c'.data.regs xF = c.data.regs xF) T1)
    (h2 : ∃ g, DetB (spec := spec) w M p (o + l1) l2 (RecOutSt w fp hp m0 q0 isB (xs ++ b1)) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB ((xs ++ b1) ++ b2) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧ c'.data.regs xF = c.data.regs xF) T2)
    (hl : l1 + l2 = l) (ht : T1 + T2 ≤ T) :
    ∃ g, DetB (spec := spec) w M p o l (RecOutSt w fp hp m0 q0 isB xs) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ (b1 ++ b2)) c' ∧ KeepScr1 hp c c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧ c'.data.regs xF = c.data.regs xF) T :=
  det_seq_ex h1 h2 hl ht (fun _ _ _ h => h.1)
    (fun _ _ _ _ ⟨_, hscr1, hA1, hS1, hF1⟩ ⟨hR2, hscr2, hA2, hS2, hF2⟩ =>
      ⟨by simpa [List.append_assoc] using hR2, fun k hk1 hk16 => (hscr2 k hk1 hk16).trans (hscr1 k hk1 hk16),
        hA2.trans hA1, hS2.trans hS1, hF2.trans hF1⟩)

theorem emitCLit2_det (b1 b2 : BitVec 8) (o : Nat) (hb : BlockAt p o (emitCLit2 b1 b2 o))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 60
      (RecOutSt w fp hp m0 q0 isB xs) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ [b1, b2]) c' ∧
        KeepScr1 hp c c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xF = c.data.regs xF)
      64 :=
  emitCLit_seq (emitCLit_det b1 o hb.left fp hp m0 q0 isB xs hw hfh)
    (emitCLit_det b2 (o + 30) hb.right fp hp m0 q0 isB (xs ++ [b1]) hw hfh) rfl le_rfl

theorem emitCVar_det (o : Nat) (hb : BlockAt p o (emitCVar o))
    (fp hp n : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs : List (BitVec 8))
    (hw : 64 ≤ w) (hn : n < 2 ^ 64) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 42
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = n)
      g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ leb n) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS)
      (42 * lebLen n + 5) := by
  refine det_param_ex (fun c => (fun s : Nat => c.data.mem (hp + s), c.data.regs xS))
    (fun ⟨scr0, rS⟩ c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = n) ∧
      (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS)
    (fun _ hc => ⟨hc, fun _ _ _ => rfl, rfl⟩) (fun ⟨scr0, rS⟩ => ?_)
  set K := lebLen n; have hK_pos : 1 ≤ K := lebLen_pos n
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := K - k
    k ≤ K ∧ RecOutSt w fp hp m0 q0 isB (xs ++ (leb n).take j) c ∧
    c.data.regs xA = n / 128 ^ j ∧ c.data.regs xF = (if j = 0 then 1 else n / 128 ^ j) ∧
    c.data.regs u4 = 0 ∧ (∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s) ∧ c.data.regs xS = rS
  have hPre : DetB (spec := spec) w M p o 2
      (fun c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = n) ∧
        (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS)
      (execs [.const xF 1, .const u4 0]) (fun _ c' => Inv K c') 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), fits_64 hw (by decide), trivial⟩)
      (fun _ _ ⟨⟨hR, hxA⟩, hscr, hrS⟩ _ => by
        simp only [Inv, Nat.sub_self, List.take_zero, List.append_nil, Nat.pow_zero, Nat.div_one, ↓reduceIte]
        exact ⟨le_rfl, recOut_avoid hR (by decide), hxA, rfl, rfl, hscr, hrS⟩) le_rfl
  have hLoop := det_while_loop (spec := spec) (M := M) (L := 38) (T := 40) (N := K) (Inv := Inv)
    hb.right (by simp [emitCVarBody]) (fun _ _ h => h.1)
    (fun _ _ pc' hI => ⟨hI.1, recOutSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ ⟨_, _, _, hxF, hu4, _, _⟩ => by
      have hne : K ≠ 0 := by omega
      simp only [Nat.sub_zero, hne, ↓reduceIte, K, leb_div_end] at hxF; simp [condHolds, hxF, hu4])
    (fun k _ hk ⟨_, _, _, hxF, hu4, _, _⟩ => by
      by_cases hj0 : K - (k + 1) = 0
      · simp only [hj0, ↓reduceIte] at hxF; simp [condHolds, hxF, hu4]
      · have hpos := leb_div_pos (K - (k + 1) - 1) n (by omega)
        rw [show K - (k + 1) - 1 + 1 = K - (k + 1) by omega] at hpos
        simp only [hj0, ↓reduceIte] at hxF; simp [condHolds, hxF, hu4, show n / 128 ^ (K - (k + 1)) ≠ 0 by omega])
    (fun k hk hbB => by
      set j := K - (k + 1); have hj_lt : j < K := by omega
      have hj_next : K - k = j + 1 := by omega
      set v := n / 128 ^ j; have hv_lt : v < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hn
      have hv_div : v / 128 = n / 128 ^ (j + 1) := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hS0 : DetB (spec := spec) w M p (o + 3) 12 (Inv (k + 1)) (execs emitCVarStep)
          (fun _ c' => (RecOutSt w fp hp m0 q0 isB (xs ++ (leb n).take j) c' ∧
            c'.data.regs xE = (BitVec.ofNat 8 (vbyte n j)).toNat) ∧
            c'.data.regs xA = n / 128 ^ (j + 1) ∧ c'.data.regs xF = n / 128 ^ (j + 1) ∧
            (∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s) ∧ c'.data.regs xS = rS) 12 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) emitCVarStep (o + 3) hbB.left.left).mono'
          (fun c ⟨_, _, hxA, _⟩ => by
            have hxAv : c.data.regs xA = v := hxA
            det_simp [emitCVarStep, hxAv, show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) + 64 = 128 from rfl]
            have h1 : 1 - (1 - v / 128) ≤ 1 := by omega
            have hm128 := Nat.mod_lt v (by decide : 0 < 128); have hdv := Nat.div_le_self v 128
            and_intros <;> exact fits_64 hw (by omega))
          (fun _ _ ⟨_, hR, hxA, _, _, hscr, hrS⟩ _ =>
            ⟨⟨recOut_avoid hR (by decide),
              by det_simp [emitCVarStep, hxA, show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) + 64 = 128 from rfl]
                 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (vbyte_lt n j)]; unfold vbyte; rw [← hv_div]⟩,
              by det_simp [emitCVarStep, hxA, show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) + 64 = 128 from rfl]; exact hv_div,
              by det_simp [emitCVarStep, hxA, show (8 : Nat) * 8 = 64 from rfl, show (64 : Nat) + 64 = 128 from rfl]; exact hv_div,
              hscr, hrS⟩) le_rfl
      have h01 := det_seq_ex
        (Q := fun _ c' => RecOutSt w fp hp m0 q0 isB ((xs ++ (leb n).take j) ++ [BitVec.ofNat 8 (vbyte n j)]) c' ∧
          c'.data.regs xA = n / 128 ^ (j + 1) ∧ c'.data.regs xF = n / 128 ^ (j + 1) ∧
          (∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s) ∧ c'.data.regs xS = rS)
        ⟨_, hS0⟩ (emitCByteReg_det (spec := spec) (M := M) (o + 15) hbB.left.right fp hp m0 q0 isB
          (xs ++ (leb n).take j) (BitVec.ofNat 8 (vbyte n j)) hw hfh) rfl le_rfl (fun _ _ _ h => h.1)
        (fun _ _ _ _ ⟨_, hxA0, hxF0, hscr0', hrS0⟩ ⟨hR1, hscr1, hA_eq, hS_eq, _, hF_eq⟩ =>
          ⟨hR1, hA_eq.trans hxA0, hF_eq.trans hxF0,
            fun s hs1 hs16 => (hscr1 s hs1 hs16).trans (hscr0' s hs1 hs16), hS_eq.trans hrS0⟩)
      exact det_seq_ex h01 ⟨_, det_const_u4_zero (spec := spec) (M := M) (o + 40) hbB.right hw⟩
        rfl le_rfl (fun _ _ _ _ => trivial)
        (fun _ _ _ _ ⟨hR1, hxA1, hxF1, hscr1, hrS1⟩ ⟨hq2, hm2, hK2, _, hu4⟩ => by
          have htk : xs ++ (leb n).take (K - k) = (xs ++ (leb n).take j) ++ [BitVec.ofNat 8 (vbyte n j)] := by
            rw [hj_next, leb_take_step hj_lt, List.append_assoc]
          have hj1_ne : K - k ≠ 0 := by omega
          exact ⟨by omega, by rw [htk]; exact recOutSt_tr hR1 hq2 hm2 (fun i hi => hK2 i (appReg_lt11 hi)),
            by rw [hj_next]; exact (hK2 xA (by decide)).trans hxA1,
            by simp only [hj1_ne, ↓reduceIte]; rw [hj_next]; exact (hK2 xF (by decide)).trans hxF1,
            hu4, fun s hs1 hs16 => (congrFun hm2 (hp + s)).trans (hscr1 s hs1 hs16),
            (hK2 xS (by decide)).trans hrS1⟩))
  exact det_seq_ex ⟨_, hPre⟩ hLoop rfl (by omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hscr_in, hrS_in⟩ _ ⟨_, hR_out, _, _, _, hscr_out, hrS_out⟩ => by
      have htake_all : (leb n).take K = leb n := List.take_length
      simp only [Nat.sub_zero, htake_all] at hR_out
      exact ⟨hR_out, fun s hs1 hs16 => (hscr_out s hs1 hs16).trans (hscr_in s hs1 hs16).symm,
        hrS_out.trans hrS_in.symm⟩)

theorem emitCFld_ite_det {o lE l T : Nat} {armE : List (RAMInstr numRegs)}
    (hb : BlockAt p o ([.const u1 0] ++ iteCode (.eq xA u1) armE [] (o + 1)))
    (hlE : armE.length = lE) (hl : lE + 3 = l) (hT3 : 3 ≤ T)
    (fp hp u : Nat) (m0 : Nat → Nat) (q0 : Nat) (isB : Bool) (xs fld : List (BitVec 8))
    (hw : 64 ≤ w) (h0 : u = 0 → fld = [])
    (hnz : u ≠ 0 → BlockAt p (o + 2) armE →
      ∃ gE, DetB (spec := spec) w M p (o + 2) lE
        (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) gE
        (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ fld) c' ∧
          KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS) (T - 3)) :
    ∃ g, DetB (spec := spec) w M p o l
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ fld) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xS = c.data.regs xS) T := by
  refine det_param_ex (fun c => (fun s : Nat => c.data.mem (hp + s), c.data.regs xS))
    (fun ⟨scr0, rS⟩ c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) ∧
      (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS)
    (fun _ hc => ⟨hc, fun _ _ _ => rfl, rfl⟩) (fun ⟨scr0, rS⟩ => ?_)
  let Mid : RAMCfg numRegs → Prop := fun c =>
    RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u ∧ c.data.regs u1 = 0 ∧
    (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS
  let Post : RAMCfg numRegs → Prop := fun c' =>
    RecOutSt w fp hp m0 q0 isB (xs ++ fld) c' ∧
    (∀ k, 1 ≤ k → k < 16 → c'.data.mem (hp + k) = scr0 k) ∧ c'.data.regs xS = rS
  have hPre : DetB (spec := spec) w M p o 1
      (fun c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = u) ∧
        (∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k) ∧ c.data.regs xS = rS)
      (execs [.const u1 0]) (fun _ c' => Mid c') 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun _ _ ⟨⟨hR, hxA⟩, hscr, hrS⟩ _ => ⟨recOut_avoid hR (by decide), hxA, rfl, hscr, hrS⟩) le_rfl
  have hIte := det_ite_empty_true (spec := spec) (M := M) (lE := lE) (l := lE + 2) (T := T - 1)
    (Mid := Mid) (Post := Post) hb.right hlE rfl
    (fun _ _ h => ⟨recOutSt_goto _ h.1, h.2⟩) (fun _ _ h => ⟨recOutSt_goto _ h.1, h.2⟩)
    (decide (u = 0)) (fun _ hc => by simp [condHolds, hc.2.1, hc.2.2.1])
    (fun ht _ ⟨hR, _, _, hscr, hrS⟩ => ⟨by simp [h0 (by simpa using ht), hR], hscr, hrS⟩)
    (fun hf hbE => by
      obtain ⟨gE, hgE⟩ := hnz (by simpa using hf) hbE
      exact ⟨gE, hgE.mono' (fun _ hc => ⟨hc.1, hc.2.1⟩)
        (fun _ _ ⟨_, _, _, hscr, hrS⟩ ⟨hR', hscr', hS'⟩ =>
          ⟨hR', fun k hk1 hk16 => (hscr' k hk1 hk16).trans (hscr k hk1 hk16), hS'.trans hrS⟩) (by omega)⟩) (by omega)
  exact det_seq_ex ⟨_, hPre⟩ hIte (by omega) (by omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hscr_in, hrS_in⟩ _ ⟨hR', hscr', hrS'⟩ =>
      ⟨hR', fun s hs1 hs16 => (hscr' s hs1 hs16).trans (hscr_in s hs1 hs16).symm, hrS'.trans hrS_in.symm⟩)

private theorem getElem_idx_eq {α : Type} (xs : List α) {i j : Nat} (h : i = j)
    (hi : i < xs.length) : xs[i]'hi = xs[j]'(h ▸ hi) := by
  subst h; rfl

theorem flatMap_enc8_length :
    ∀ bs : List (BitVec 8), (bs.flatMap BitCodec.encode).length = 8 * bs.length
  | [] => rfl
  | b :: bs => by
    rw [List.flatMap_cons, List.length_append, enc8_length, flatMap_enc8_length bs,
      List.length_cons]
    omega

theorem flatMap_enc8_getElem :
    ∀ (bs : List (BitVec 8)) (j t : Nat) (hj : j < bs.length) (ht : t < 8),
      (bs.flatMap BitCodec.encode)[8 * j + t]'(by rw [flatMap_enc8_length]; omega) =
        (bs[j]'hj).toNat.testBit t
  | [], _, _, hj, _ => by simp at hj
  | b :: bs, 0, t, _, ht => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [enc8_length]; exact ht)]
    simp only [BitCodec.encode, List.getElem_ofFn]; rfl
  | b :: bs, j + 1, t, hj, ht => by
    have h8 : (BitCodec.encode b).length = 8 := enc8_length b
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [h8]; omega)]
    have hidx := getElem_idx_eq (bs.flatMap BitCodec.encode)
      (show 8 * (j + 1) + t - (BitCodec.encode b).length = 8 * j + t by rw [h8]; omega)
      (by rw [flatMap_enc8_length, h8]; simp only [List.length_cons] at hj; omega)
    rw [hidx]
    exact flatMap_enc8_getElem bs j t (by simp only [List.length_cons] at hj; omega) ht

theorem emitCRaw32_det (o : Nat) (hb : BlockAt p o (emitCRaw32 o))
    (fp hp a S0 : Nat) (bs32 : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hlen32 : bs32.length = 32) (ha_lt : ∀ i, i < S0 + 256 → a + i / w < hp)
    (hbs : ∀ i (hi : i < 256), sb w m0 a (S0 + i) =
      (bs32.flatMap BitCodec.encode)[i]'(by rw [flatMap_enc8_length, hlen32]; omega))
    (hfS : Fits w (S0 + 256)) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 65
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ bs32) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256)
      2000 := by
  have hw0 : 0 < w := by omega
  refine det_param_ex (fun c => fun s : Nat => c.data.mem (hp + s))
    (fun scr0 c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧
      ∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k)
    (fun _ hc => ⟨hc, fun _ _ _ => rfl⟩) (fun scr0 => ?_)
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := 32 - k
    k ≤ 32 ∧ RecOutSt w fp hp m0 q0 isB (xs ++ bs32.take j) c ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0 + 8 * j ∧ c.data.regs xF = k ∧ c.data.regs u4 = 0 ∧
    ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s
  have hPre : DetB (spec := spec) w M p o 5
      (fun c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧
        ∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k)
      (execs (const32 xF ++ [.const u4 0])) (fun _ c' => Inv 32 c') 5 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ _ => by det_simp [const32]; and_intros <;> exact fits_64 hw (by decide))
      (fun _ _ ⟨⟨hR, hxA, hxS⟩, hscr⟩ _ => by
        simp only [Inv, Nat.sub_self, List.take_zero, List.append_nil, Nat.mul_zero, Nat.add_zero]
        exact ⟨le_rfl, recOut_avoid hR (by decide), hxA, hxS, rfl, rfl, hscr⟩) le_rfl
  have hLoop := det_while_loop (spec := spec) (M := M) (L := 58) (T := 60) (N := 32) (Inv := Inv)
    hb.right (by simp [emitCRaw32Body]) (fun _ _ h => h.1)
    (fun _ _ pc' hI => ⟨hI.1, recOutSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4])
    (fun k hk hbB => by
      set j := 32 - (k + 1); have hj_lt : j < bs32.length := by omega
      have hj_next : 32 - k = j + 1 := by omega
      set S := S0 + 8 * j
      have hfa : Fits w (a + S / w + 1) := fits_mono hfh (by have := ha_lt S (by omega); omega)
      have hR := (rdK_det (spec := spec) (M := M) (o + 6) 8 1 hbB.left.left.left a S hw (by decide)
        (by decide) (by decide) hfa (fits_mono hfS (by omega))).mono'
        (Pre' := Inv (k + 1))
        (Q' := fun _ c' => RecOutSt w fp hp m0 q0 isB (xs ++ bs32.take j) c' ∧
          c'.data.regs u3 = (bs32[j]'hj_lt).toNat ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs xF = k + 1 ∧
          ∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s)
        (fun _ hc => ⟨hc.2.1.1.2.2.2.1, hc.2.1.1.2.2.2.2.1, hc.2.2.1, hc.2.2.2.1⟩)
        (fun c _ ⟨_, hR0, hxA, hxS, hxF, _, hscr⟩ ⟨hq', hm', hK', hu3⟩ => by
          have hrd_eq : rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 8 =
              (bs32[j]'hj_lt).toNat := by
            apply Nat.eq_of_testBit_eq; intro t; by_cases ht : t < 8
            · rw [rdVal_sb hw0 c.data.mem a S 8 t (by omega) ht]
              have hsb : sb w c.data.mem a (S + t) = sb w m0 a (S + t) := by
                unfold sb; rw [hR0.1.2.2.2.2.2.2.2.2.1 _ (ha_lt (S + t) (by omega))]
              rw [hsb, show S + t = S0 + (8 * j + t) by omega, hbs (8 * j + t) (by omega),
                flatMap_enc8_getElem bs32 j t hj_lt ht]
            · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ 8 (by omega)) (by omega),
                testBit_false_of_lt_pow (bs32[j]'hj_lt).isLt (by omega)]
          exact ⟨⟨appendSt17_keep hR0.1 hq' hm' hK', (congrFun hm' (hp + sRem)).trans hR0.2⟩,
            hu3.trans hrd_eq, (hK' xA (by decide)).trans hxA, (hK' xS (by decide)).trans hxS,
            (hK' xF (by decide)).trans hxF, fun s hs1 hs16 => (congrFun hm' (hp + s)).trans (hscr s hs1 hs16)⟩) le_rfl
      have h01 := det_seq_ex
        (Q := fun _ c' => (RecOutSt w fp hp m0 q0 isB (xs ++ bs32.take j) c' ∧ c'.data.regs xE = (bs32[j]'hj_lt).toNat) ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs xF = k + 1 ∧
          ∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s)
        ⟨_, hR⟩ ⟨_, det_copy_rec (spec := spec) (M := M) (o + 33) xE u3 hbB.left.left.right (by decide)⟩
        rfl le_rfl (fun _ _ _ _ => trivial)
        (fun _ _ _ _ ⟨hR1, hu3, hxA, hxS, hxF, hscr⟩ ⟨hq, hm, hE, hK⟩ =>
          ⟨⟨recOutSt_tr hR1 hq hm (fun i hi => hK i (fun h => by subst h; simp +decide at hi)), hE.trans hu3⟩,
            (hK xA (by decide)).trans hxA, (hK xS (by decide)).trans hxS, (hK xF (by decide)).trans hxF,
            fun s hs1 hs16 => (congrFun hm (hp + s)).trans (hscr s hs1 hs16)⟩)
      have h012 := det_seq_ex
        (Q := fun _ c' => RecOutSt w fp hp m0 q0 isB ((xs ++ bs32.take j) ++ [bs32[j]'hj_lt]) c' ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs xF = k + 1 ∧
          ∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s)
        h01 (emitCByteReg_det (spec := spec) (M := M) (o + 34) hbB.left.right fp hp m0 q0 isB
        (xs ++ bs32.take j) (bs32[j]'hj_lt) hw hfh) rfl le_rfl (fun _ _ _ h => h.1)
        (fun _ _ _ _ ⟨_, hxA0, hxS0, hxF0, hscr0'⟩ ⟨hR1, hscr1, hA1', hS1', _, hF1'⟩ =>
          ⟨hR1, hA1'.trans hxA0, hS1'.trans hxS0, hF1'.trans hxF0,
            fun s hs1 hs16 => (hscr1 s hs1 hs16).trans (hscr0' s hs1 hs16)⟩)
      have hSt : DetB (spec := spec) w M p (o + 59) 5
          (fun c => RecOutSt w fp hp m0 q0 isB ((xs ++ bs32.take j) ++ [bs32[j]'hj_lt]) c ∧
            c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xF = k + 1 ∧
            ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s)
          (execs [.const u4 8, .bin .add xS xS u4, .const u4 1, .bin .sub xF xF u4, .const u4 0])
          (fun _ c' => Inv k c') 5 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 59) hbB.right).mono'
          (fun _ ⟨_, _, hxS, hxF, _⟩ => by
            det_simp [hxS, hxF]
            exact ⟨fits_64 hw (by decide), fits_mono hfS (by omega), fits_64 hw (by decide),
              fits_64 hw (by omega), fits_64 hw (by decide)⟩)
          (fun _ _ ⟨hR1, hxA1, hxS, hxF, hscr1⟩ _ => by
            have htk : xs ++ bs32.take (32 - k) = (xs ++ bs32.take j) ++ [bs32[j]'hj_lt] := by
              rw [hj_next, List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some, List.append_assoc]
            exact ⟨by omega, by rw [htk]; exact recOut_avoid hR1 (by decide), hxA1,
              by det_simp [hxS]; omega, by det_simp [hxF]; omega, rfl, hscr1⟩) le_rfl
      exact det_seq_ex h012 ⟨_, hSt⟩ rfl (by omega) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
  exact det_seq_ex ⟨_, hPre⟩ hLoop rfl (by omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hscr_in⟩ _ ⟨_, hR_out, hxA_out, hxS_out, _, _, hscr_out⟩ => by
      have htake32 : bs32.take 32 = bs32 := List.take_of_length_le (by omega)
      simp only [Nat.sub_zero, htake32] at hR_out hxS_out
      exact ⟨hR_out, fun s hs1 hs16 => (hscr_out s hs1 hs16).trans (hscr_in s hs1 hs16).symm, hxA_out, hxS_out⟩)

private theorem take_append_min (xs bs : List (BitVec 8)) (C : Nat) :
    (xs ++ bs).take C = xs.take C ++ bs.take (min (C - xs.length) bs.length) := by
  rw [List.take_append]
  congr 1
  exact List.take_eq_take_min

private theorem fl_getElem_take (bs : List (BitVec 8)) (N t : Nat) (hN : N ≤ bs.length)
    (ht : t < 9 * N) :
    (fl (bs.take N))[t]'(by rw [fl_length, List.length_take, Nat.min_eq_left hN]; exact ht) =
      (fl bs)[t]'(by rw [fl_length]; omega) := by
  have heq : fl (bs.take N) = (fl bs).take (9 * N) := fl_take bs N
  simp only [heq]
  exact List.getElem_take

theorem emitCFramedBytes_det (o : Nat) (hb : BlockAt p o (emitCFramedBytes o))
    (fp hp a S0 : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (ha_lt : ∀ i, i < S0 + 9 * bs.length → a + i / w < hp)
    (hbs : ∀ i (hi : i < 9 * bs.length), sb w m0 a (S0 + i) =
      (fl bs)[i]'(by rw [fl_length]; exact hi))
    (hfS : Fits w (S0 + 9 * bs.length)) (hfa : Fits w (a + (S0 + 9 * bs.length) / w + 1))
    (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 46
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ c.data.regs xF = bs.length)
      g
      (fun c c' => RecOutSt w fp hp m0 q0 isB (xs ++ bs) c' ∧
        KeepScr1 hp c c' ∧ c'.data.regs xA = a)
      (38 * ((recCapBytes - xs.length) - (recCapBytes - (xs ++ bs).length)) + 10) := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  refine det_param _ (fun c => (c.data.mem, fun i : Fin numRegs => c.data.regs i))
    (fun ⟨mc, rs⟩ c => (RecOutSt w fp hp m0 q0 isB xs c ∧
      c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ c.data.regs xF = bs.length) ∧
      c.data.mem = mc ∧ ∀ i : Fin numRegs, c.data.regs i = rs i)
    _ (fun _ hc => ⟨hc, rfl, fun _ => rfl⟩) (fun ⟨mc, rs⟩ => ?_)
  set rem := recCapBytes - xs.length; set N := min rem bs.length
  have hN_le_rem : N ≤ rem := Nat.min_le_left _ _
  have hN_le_bs : N ≤ bs.length := Nat.min_le_right _ _
  have hrem_le : rem ≤ recCapBytes := Nat.sub_le _ _
  have hN_diff : N = rem - (recCapBytes - (xs ++ bs).length) := by simp only [N, rem, List.length_append]; omega
  set P0 := (isB :: fl (xs.take recCapBytes)).length
  have hP0_N : P0 + 9 * N ≤ 6912001 := by
    dsimp only [P0]; rw [List.length_cons, fl_length, List.length_take]; dsimp only [rem, recCapBytes] at hN_le_rem ⊢; omega
  set m1 := Function.update mc hp (rem - N); set rs1 := Function.update rs xE (S0 + 9 * N)
  have hPrep : DetB (spec := spec) w M p o 8
      (fun c => (RecOutSt w fp hp m0 q0 isB xs c ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ c.data.regs xF = bs.length) ∧
        c.data.mem = mc ∧ ∀ i : Fin numRegs, c.data.regs i = rs i)
      (execs emitCFramedPrep)
      (fun _ c' => CopyInv w a (hp + 17) S0 P0 N m1 rs1 q0 N c') 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) emitCFramedPrep o hb.left).mono'
      (fun c ⟨⟨⟨hA, hrem⟩, _, hxS, hxF⟩, _, _⟩ => by
        have hrem0 : c.data.mem hp = rem := by simpa [sRem] using hrem
        have hmin_eq : rem - (rem - bs.length) = N := by dsimp [N]; omega
        det_simp [emitCFramedPrep, hA.2.2.1, hxS, hxF, hrem0, hmin_eq]
        have hrem64 : rem < 2 ^ 64 := lt_of_le_of_lt hrem_le (by decide)
        have hN64 : N < 2 ^ 64 := lt_of_le_of_lt hN_le_rem hrem64
        exact ⟨fits_64 hw (lt_of_le_of_lt (Nat.sub_le _ _) hrem64), fits_64 hw hN64,
          fits_64 hw (lt_of_le_of_lt (Nat.sub_le _ _) hrem64), fits_64 hw (by decide),
          fits_64 hw (by dsimp [recCapBytes] at hrem_le; omega), fits_mono hfS (by omega)⟩)
      (fun c _ ⟨⟨⟨hA, hrem⟩, hxA, hxS, hxF⟩, hmc, hrs⟩ _ => by
        obtain ⟨hq, _, hHp, hW, hM, hB, hD, hP, _, _, hinv⟩ := hA
        have hrem0 : mc hp = rem := by rw [← hmc]; simpa [sRem] using hrem
        have hmin_eq : rem - (rem - bs.length) = N := by dsimp [N]; omega
        have hm_eq : (execs emitCFramedPrep c).data.mem = m1 := by
          det_simp [emitCFramedPrep, hHp, hxF, hmc, hrem0, hmin_eq, m1]
        have hav := execs_avoidRegs [xW, xMask, xA, xD, xB, xS, xP] emitCFramedPrep c (by rfl)
        simp only [CopyInv, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
        refine ⟨le_rfl, (execs_queries _ _).trans hq,
          (hav xW (by decide)).trans hW, (hav xMask (by decide)).trans hM, (hav xA (by decide)).trans hxA,
          (hav xD (by decide)).trans hD, by det_simp [emitCFramedPrep, hHp, hxS, hxF, hmc, hrem0, hmin_eq]; omega,
          (hav xB (by decide)).trans hB, (hav xS (by decide)).trans hxS,
          by dsimp only [P0]; exact (hav xP (by decide)).trans hP, ?_,
          fun _ _ => by rw [hm_eq], fun _ _ => by rw [hm_eq], fun _ ht => by simp at ht,
          by rw [hm_eq]; dsimp only [m1]; rw [Function.update_of_ne (by generalize P0 / w = q; omega), ← hmc]; exact hinv⟩
        intro i hi _ _
        by_cases hE' : i = xE
        · subst hE'; det_simp [emitCFramedPrep, hHp, hxS, hxF, hmc, hrem0, hmin_eq, rs1]; omega
        · have h11 : i ≠ u1 := fun h => by subst h; simp at hi
          have h12 : i ≠ u2 := fun h => by subst h; simp at hi
          have h13 : i ≠ u3 := fun h => by subst h; simp at hi
          have h14 : i ≠ u4 := fun h => by subst h; simp at hi
          det_simp [emitCFramedPrep, hE', h11, h12, h13, h14, rs1]; exact hrs i) le_rfl
  have hdiv_N : (P0 + 9 * N) / w ≤ 6912001 / 64 :=
    le_trans (Nat.div_le_div_right hP0_N) (Nat.div_le_div_left hw (by decide))
  obtain ⟨gL, hgL⟩ := copyLoop_det (spec := spec) (M := M) (o + 8) hb.right a (hp + 17) S0 P0 N
    m1 rs1 q0 hw16 (fits_mono hfS (by omega))
    (fits_mono hfa (by have := Nat.div_le_div_right (c := w) (show S0 + 9 * N ≤ S0 + 9 * bs.length by omega); omega))
    (fits_64 hw (by omega)) (fits_mono hfh (by omega)) (fun i hi => lt_trans (ha_lt i (by omega)) (by omega))
  refine ⟨_, (DetB.len_eq (len' := 46) (det_seq hPrep hgL (fun _ _ _ h => h)) rfl).mono'
    (fun _ h => h)
    (fun c c' ⟨⟨⟨hA0, _⟩, _, _, _⟩, hmc, hrs⟩ ⟨_, _, hq1, hW1, hM1, hA1, hD1, _, hB1, _, hP1, hrs1,
      hlow1, hpre1, hcopy1, hinv1⟩ _ => ?_) (by rw [hN_diff]; omega)⟩
  subst hmc; obtain ⟨_, hFp0, hHp0, _, _, _, _, _, hlow0, hbits0, _⟩ := hA0
  simp only [Nat.sub_zero] at hP1 hcopy1 hinv1
  have hfl_all : isB :: fl ((xs ++ bs).take recCapBytes) = (isB :: fl (xs.take recCapBytes)) ++ fl (bs.take N) := by
    rw [take_append_min xs bs recCapBytes, fl_append, List.cons_append]
  have hflN_len : (fl (bs.take N)).length = 9 * N := by rw [fl_length, List.length_take, Nat.min_eq_left hN_le_bs]
  have hout_len : (isB :: fl ((xs ++ bs).take recCapBytes)).length = P0 + 9 * N := by rw [hfl_all, List.length_append, hflN_len]
  refine ⟨⟨⟨hq1,
    by rw [hrs1 regFp (by decide) (by decide) (by decide)]; dsimp only [rs1]; rw [Function.update_of_ne (by decide)]; exact (hrs regFp).symm.trans hFp0,
    by rw [hrs1 regHp (by decide) (by decide) (by decide)]; dsimp only [rs1]; rw [Function.update_of_ne (by decide)]; exact (hrs regHp).symm.trans hHp0,
    hW1, hM1, hB1, hD1, by rw [hout_len]; exact hP1,
    fun x hx => by rw [hlow1 x (by omega)]; dsimp only [m1]; rw [Function.update_of_ne (by omega)]; exact hlow0 x hx,
    ?_, by rw [hout_len]; exact hinv1⟩,
    by rw [hlow1 (hp + sRem) (by dsimp [sRem]; omega)]; dsimp only [m1, sRem, rem]; simp only [Nat.add_zero, Function.update_self, hN_diff, List.length_append]; omega⟩,
    fun s hs1 hs16 => by rw [hlow1 (hp + s) (by omega)]; dsimp only [m1]; rw [Function.update_of_ne (by omega)], hA1⟩
  intro i hi; simp only [hfl_all]
  by_cases hilt : i < P0
  · rw [hpre1 i hilt, List.getElem_append_left hilt]; unfold sb; dsimp only [m1]
    rw [Function.update_of_ne (by generalize i / w = q; omega)]; exact hbits0 i hilt
  · obtain ⟨t, rfl⟩ : ∃ t, i = P0 + t := ⟨i - P0, by omega⟩
    have ht : t < 9 * N := by rw [hfl_all, List.length_append, hflN_len] at hi; omega
    rw [hcopy1 t ht, List.getElem_append_right (by dsimp [P0]; omega),
      getElem_idx_eq (fl (bs.take N)) (show P0 + t - (isB :: fl (xs.take recCapBytes)).length = t by dsimp [P0]; omega) (by rw [hflN_len]; dsimp [P0]; omega)]
    have hm1_sb : sb w m1 a (S0 + t) = sb w m0 a (S0 + t) := by
      unfold sb; dsimp only [m1]; rw [Function.update_of_ne (by have := ha_lt (S0 + t) (by omega); omega)]
      exact congrArg (fun v => v.testBit ((S0 + t) % w)) (hlow0 _ (ha_lt (S0 + t) (by omega)))
    rw [hm1_sb, hbs t (by omega), fl_getElem_take bs N t hN_le_bs ht]

private def padBytes (K : Nat) (bs : List (BitVec 8)) : List (BitVec 8) :=
  bs.take K ++ List.replicate (K - bs.length) 0#8

private theorem padBytes_length (K : Nat) (bs : List (BitVec 8)) :
    (padBytes K bs).length = K := by
  simp only [padBytes, List.length_append, List.length_take, List.length_replicate]; omega

private theorem padBytes_getElem (K : Nat) (bs : List (BitVec 8)) (j : Nat) (hj : j < K) :
    (padBytes K bs)[j]'(by rw [padBytes_length]; exact hj) =
      if h : j < bs.length then bs[j]'h else 0#8 := by
  unfold padBytes
  split_ifs with h
  · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
  · rw [List.getElem_append_right (by rw [List.length_take]; omega), List.getElem_replicate]

theorem fl_getD_byte :
    ∀ (bs : List (BitVec 8)) (j t : Nat) (hj : j < bs.length) (_ : t < 9),
      (fl bs).getD (9 * j + t) false = (2 * (bs[j]'hj).toNat + 1).testBit t
  | [], _, _, hj, _ => by simp at hj
  | b :: bs, 0, t, _, ht => by
    have h9 : t < (true :: BitCodec.encode b).length := by rw [List.length_cons, enc8_length]; exact ht
    rw [fl_cons, Nat.mul_zero, Nat.zero_add,
      Computational.Proofs.WordRAM.Compile.Templates.BytesOps.gD_app_l h9]
    simp only [List.getD, List.getElem?_eq_getElem h9, Option.getD_some, List.getElem_cons_zero]
    rcases t with _ | t'
    · exact (frame_testBit_zero _).symm
    · rw [frame_testBit_succ]
      simp only [List.getElem_cons_succ, BitCodec.encode, List.getElem_ofFn]; rfl
  | b :: bs, j + 1, t, hj, ht => by
    rw [fl_cons, Computational.Proofs.WordRAM.Compile.Templates.BytesOps.gD_app_r
      (by rw [List.length_cons, enc8_length]; omega)]
    simp only [List.length_cons, enc8_length, show 9 * (j + 1) + t - (8 + 1) = 9 * j + t by omega,
      List.getElem_cons_succ]
    exact fl_getD_byte bs j t (by simp only [List.length_cons] at hj; omega) ht

private theorem execs_rdCode_u4 (c : RAMCfg numRegs) : (execs rdCode c).data.regs u4 = 1 := by
  det_simp [rdCode]

theorem emitCPad_det (k1 k2 o : Nat) (hb : BlockAt p o (emitCPad k1 k2 o))
    (fp hp hb_base p_bs : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat)
    (isB : Bool) (xs : List (BitVec 8)) (hw : 64 ≤ w)
    (hk1 : k1 < 2 ^ 64) (hk2 : k2 < 2 ^ 64) (hK64 : 9 * (k1 * k2) < 2 ^ 64)
    (hblob : BlobAt w m0 hb_base hp p_bs (BitCodec.encode bs))
    (hf_enc : Fits w (9 * bs.length + 1)) (hfh : Fits w (hp + 108020)) :
    ∃ g, DetB (spec := spec) w M p o 67
      (fun c => RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u1 = p_bs)
      g
      (fun c c' => RecOutSt w fp hp m0 q0 isB
          (xs ++ (bs.take (k1 * k2) ++ List.replicate (k1 * k2 - bs.length) 0#8)) c' ∧
        KeepScr1 hp c c')
      (63 * (k1 * k2) + 10) := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  refine det_param_ex (fun c => fun s : Nat => c.data.mem (hp + s))
    (fun scr0 c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u1 = p_bs) ∧
      ∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k)
    (fun _ hc => ⟨hc, fun _ _ _ => rfl⟩) (fun scr0 => ?_)
  set K := k1 * k2; have ⟨hm_hdr, _, hp_top, _⟩ := hblob
  have henc_len : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
    rw [encode_eq_fl, List.length_append, fl_length]; simp
  have hp_lt_hp : p_bs < hp := by omega
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := K - k
    k ≤ K ∧ RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c ∧
    c.data.regs xA = p_bs ∧ c.data.regs xS = 9 * min j bs.length ∧ c.data.regs xF = k ∧ c.data.regs u4 = 0 ∧
    ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s
  have hPre : DetB (spec := spec) w M p o 6
      (fun c => (RecOutSt w fp hp m0 q0 isB xs c ∧ c.data.regs u1 = p_bs) ∧
        ∀ k, 1 ≤ k → k < 16 → c.data.mem (hp + k) = scr0 k)
      (execs [.copy xA u1, .const xS 0, .const xF k1, .const u5 k2, .bin .mul xF xF u5, .const u4 0])
      (fun _ c' => Inv K c') 6 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ _ => by det_simp []; exact ⟨fits_64 hw (by decide), fits_64 hw hk1, fits_64 hw hk2,
        fits_64 hw (by dsimp [K] at hK64; omega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨⟨hR, hu1⟩, hscr⟩ _ => by
        simp only [Inv, Nat.sub_self, List.take_zero, List.append_nil, Nat.zero_min, Nat.mul_zero]
        exact ⟨le_rfl, recOut_avoid hR (by rfl), hu1, rfl, rfl, rfl, hscr⟩) le_rfl
  have hLoop := det_while_loop (spec := spec) (M := M) (L := 59) (T := 61) (N := K) (Inv := Inv)
    hb.right (by simp [emitCPadBody]) (fun _ _ h => h.1)
    (fun _ _ pc' hI => ⟨hI.1, recOutSt_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4])
    (fun k hk hbB => by
      set j := K - (k + 1); have hjK : j < K := by omega
      have hj_next : K - k = j + 1 := by omega
      set bCur : BitVec 8 := (padBytes K bs)[j]'(by rw [padBytes_length]; exact hjK)
      let MidHd : RAMCfg numRegs → Prop := fun c =>
        RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c ∧
        c.data.regs xA = p_bs ∧ c.data.regs xS = 9 * min j bs.length ∧ c.data.regs xF = k + 1 ∧
        c.data.regs u2 = 9 * bs.length ∧ c.data.regs u4 = 1 ∧ ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s
      let MidIte : RAMCfg numRegs → Prop := fun c =>
        (RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c ∧ c.data.regs xE = bCur.toNat) ∧
        c.data.regs xA = p_bs ∧ c.data.regs xS = 9 * min (j + 1) bs.length ∧
        c.data.regs xF = k + 1 ∧ ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s
      have hHd : DetB (spec := spec) w M p (o + 7) 3 (Inv (k + 1))
          (execs [.load u2 xA, .const u4 1, .bin .sub u2 u2 u4]) (fun _ c' => MidHd c') 3 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 7) hbB.left.left.left).mono'
          (fun c ⟨_, ⟨hA, _⟩, hxA, _⟩ => by
            have hm_p : c.data.mem p_bs = 9 * bs.length + 1 := by rw [hA.2.2.2.2.2.2.2.2.1 p_bs hp_lt_hp, hm_hdr, henc_len]
            det_simp [hxA, hm_p]; exact ⟨fits_64 hw (by decide), fits_mono hf_enc (by omega)⟩)
          (fun c _ ⟨_, hR, hxA, hxS, hxF, _, hscr⟩ _ => by
            have hm_p : c.data.mem p_bs = 9 * bs.length + 1 := by rw [hR.1.2.2.2.2.2.2.2.2.1 p_bs hp_lt_hp, hm_hdr, henc_len]
            exact ⟨recOut_avoid hR (by decide), hxA, hxS, hxF, by det_simp [hxA, hm_p]; omega, rfl, hscr⟩) le_rfl
      have hIte := det_ite_both (spec := spec) (M := M) (lE := 1) (lT := 25) (l := 28) (T := 28)
        (Mid := MidHd) (Post := MidIte) hbB.left.left.right rfl (by simp [rdCode]) rfl
        (fun _ _ h => ⟨recOutSt_goto _ h.1, h.2⟩) (fun _ _ h => ⟨⟨recOutSt_goto _ h.1.1, h.1.2⟩, h.2⟩)
        (decide (j < bs.length))
        (fun _ hc => by
          simp only [condHolds, hc.2.2.1, hc.2.2.2.2.1]
          by_cases h : j < bs.length
          · rw [Nat.min_eq_left (le_of_lt h)]; simp [h]
          · rw [Nat.min_eq_right (by omega)]; simp [h])
        (fun ht hbT => by
          have hj_bs : j < bs.length := by simpa using ht
          have hmin_j : min j bs.length = j := Nat.min_eq_left (le_of_lt hj_bs)
          have hmin_j1 : min (j + 1) bs.length = j + 1 := Nat.min_eq_left (by omega)
          have hbCur_eq : bCur = bs[j]'hj_bs := by simp [bCur, padBytes_getElem K bs j hjK, hj_bs]
          have hdiv_le : (9 * j) / w + 1 ≤ wordsFor w (BitCodec.encode bs).length := by
            rw [henc_len]; have := Computational.Proofs.WordRAM.Compile.Templates.ConvFin.div_lt_wordsFor hw0
              (show 9 * j < 9 * bs.length + 1 by omega); omega
          have hT0 : DetB (spec := spec) w M p (o + 13) 1 MidHd (execs [.bin .add xA xA u4])
              (fun _ c' => RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c' ∧
                c'.data.regs xA = p_bs + 1 ∧ c'.data.regs xS = 9 * j ∧ c'.data.regs xF = k + 1 ∧
                ∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s) 1 :=
            (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 13) hbT.left.left).mono'
              (fun _ ⟨_, hxA, _, _, _, hu4, _⟩ => by det_simp [hxA, hu4]; exact fits_mono hfh (by omega))
              (fun _ _ ⟨hR, hxA, hxS, hxF, _, hu4, hscr⟩ _ => by
                rw [hmin_j] at hxS; exact ⟨recOut_avoid hR (by decide), by det_simp [hxA, hu4], hxS, hxF, hscr⟩) le_rfl
          have hTR := (rd_det (spec := spec) (M := M) (o + 14) hbT.left.right (p_bs + 1) (9 * j) hw16
            (fits_mono hfh (by omega)) (fits_mono hf_enc (by omega))).mono'
            (Pre' := fun c => RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c ∧
              c.data.regs xA = p_bs + 1 ∧ c.data.regs xS = 9 * j ∧ c.data.regs xF = k + 1 ∧
              ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s)
            (Q' := fun _ c' => RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c' ∧
              c'.data.regs u3 = 2 * bCur.toNat + 1 ∧ c'.data.regs u4 = 1 ∧
              c'.data.regs xA = p_bs + 1 ∧ c'.data.regs xS = 9 * j ∧ c'.data.regs xF = k + 1 ∧
              ∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s)
            (fun _ hc => ⟨hc.1.1.2.2.2.1, hc.1.1.2.2.2.2.1, hc.2.1, hc.2.2.1, hc.1.1.2.2.2.2.2.1⟩)
            (fun c _ ⟨hR, hxA, hxS, hxF, hscr⟩ ⟨hq', hm', hK', hu3⟩ => by
              have hrd_eq : rdVal w (c.data.mem (p_bs + 1 + (9 * j) / w))
                  (c.data.mem (p_bs + 1 + (9 * j) / w + 1)) ((9 * j) % w) 9 = 2 * bCur.toNat + 1 := by
                apply Nat.eq_of_testBit_eq; intro t; by_cases ht' : t < 9
                · rw [rdVal_sb hw0 c.data.mem (p_bs + 1) (9 * j) 9 t (by omega) ht']
                  have hdiv_t : (9 * j + t) / w + 1 ≤ wordsFor w (BitCodec.encode bs).length := by
                    rw [henc_len]; have := Computational.Proofs.WordRAM.Compile.Templates.ConvFin.div_lt_wordsFor hw0
                      (show 9 * j + t < 9 * bs.length + 1 by omega); omega
                  have hsb_c : sb w c.data.mem (p_bs + 1) (9 * j + t) = sb w m0 (p_bs + 1) (9 * j + t) := by
                    unfold sb; rw [hR.1.2.2.2.2.2.2.2.2.1 _ (by omega)]
                  rw [hsb_c, sb_blob_fl hw0 hblob (9 * j + t) (by omega), fl_getD_byte bs j t hj_bs ht', ← hbCur_eq]
                · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ 9 (by omega)) (by omega),
                    testBit_false_of_lt_pow (frame_lt _ bCur.isLt) (by omega)]
              exact ⟨⟨appendSt17_keep hR.1 hq' hm' hK', (congrFun hm' (hp + sRem)).trans hR.2⟩,
                hu3.trans hrd_eq, execs_rdCode_u4 c, (hK' xA (by decide)).trans hxA, (hK' xS (by decide)).trans hxS,
                (hK' xF (by decide)).trans hxF, fun s hs1 hs16 => (congrFun hm' (hp + s)).trans (hscr s hs1 hs16)⟩) le_rfl
          have hT2 : DetB (spec := spec) w M p (o + 33) 5
              (fun c => RecOutSt w fp hp m0 q0 isB (xs ++ (padBytes K bs).take j) c ∧
                c.data.regs u3 = 2 * bCur.toNat + 1 ∧ c.data.regs u4 = 1 ∧
                c.data.regs xA = p_bs + 1 ∧ c.data.regs xS = 9 * j ∧ c.data.regs xF = k + 1 ∧
                ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s)
              (execs [.bin .sub xA xA u4, .const u4 1, .bin .shiftRight xE u3 u4, .const u4 9, .bin .add xS xS u4])
              (fun _ c' => MidIte c') 5 :=
            (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 33) hbT.right).mono'
              (fun _ ⟨_, hu3, hu4, hxA, hxS, _, _⟩ => by
                have hb_lt := bCur.isLt; det_simp [hu3, hu4, hxA, hxS]
                exact ⟨fits_mono hfh (by omega), fits_64 hw (by decide),
                  fits_64 hw (lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)),
                  fits_64 hw (by decide), fits_mono hf_enc (by omega)⟩)
              (fun _ _ ⟨hR, hu3, hu4, hxA, hxS, hxF, hscr⟩ _ =>
                ⟨⟨recOut_avoid hR (by decide), by det_simp [hu3]; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega⟩,
                  by det_simp [hxA, hu4]; omega, by rw [hmin_j1]; det_simp [hxS]; omega, hxF, hscr⟩) le_rfl
          exact det_seq_ex (det_seq_ex ⟨_, hT0⟩ ⟨_, hTR⟩ rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
            ⟨_, hT2⟩ rfl (by omega) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
        (fun hf hbE => by
          have hj_ge : ¬ j < bs.length := by simpa using hf
          have hmin_j : min j bs.length = bs.length := Nat.min_eq_right (by omega)
          have hmin_j1 : min (j + 1) bs.length = bs.length := Nat.min_eq_right (by omega)
          have hbCur_eq : bCur = 0#8 := by simp [bCur, padBytes_getElem K bs j hjK, hj_ge]
          exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const xE 0] _ hbE).mono'
            (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
            (fun _ _ ⟨hR, hxA, hxS, hxF, _, _, hscr⟩ _ => by
              rw [hmin_j] at hxS; exact ⟨⟨recOut_avoid hR (by decide), by det_simp [hbCur_eq]⟩,
                hxA, by rw [hmin_j1]; exact hxS, hxF, hscr⟩) (by decide)⟩) (by decide)
      have h01 := det_seq_ex ⟨_, hHd⟩ hIte rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
      have h012 := det_seq_ex
        (Q := fun _ c' => RecOutSt w fp hp m0 q0 isB ((xs ++ (padBytes K bs).take j) ++ [bCur]) c' ∧
          c'.data.regs xA = p_bs ∧ c'.data.regs xS = 9 * min (j + 1) bs.length ∧
          c'.data.regs xF = k + 1 ∧ ∀ s, 1 ≤ s → s < 16 → c'.data.mem (hp + s) = scr0 s)
        h01 (emitCByteReg_det (spec := spec) (M := M) (o + 38) hbB.left.right fp hp m0 q0 isB
        (xs ++ (padBytes K bs).take j) bCur hw hfh) rfl le_rfl (fun _ _ _ h => h.1)
        (fun _ _ _ _ ⟨_, hxA0, hxS0, hxF0, hscr0'⟩ ⟨hR1, hscr1, hA1', hS1', _, hF1'⟩ =>
          ⟨hR1, hA1'.trans hxA0, hS1'.trans hxS0, hF1'.trans hxF0,
            fun s hs1 hs16 => (hscr1 s hs1 hs16).trans (hscr0' s hs1 hs16)⟩)
      have hTl : DetB (spec := spec) w M p (o + 63) 3
          (fun c => RecOutSt w fp hp m0 q0 isB ((xs ++ (padBytes K bs).take j) ++ [bCur]) c ∧
            c.data.regs xA = p_bs ∧ c.data.regs xS = 9 * min (j + 1) bs.length ∧
            c.data.regs xF = k + 1 ∧ ∀ s, 1 ≤ s → s < 16 → c.data.mem (hp + s) = scr0 s)
          (execs [.const u4 1, .bin .sub xF xF u4, .const u4 0]) (fun _ c' => Inv k c') 3 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 63) hbB.right).mono'
          (fun _ ⟨_, _, _, hxF, _⟩ => by
            det_simp [hxF]; exact ⟨fits_64 hw (by decide), fits_64 hw (by dsimp [K] at hk hK64; omega), fits_64 hw (by decide)⟩)
          (fun _ _ ⟨hR1, hxA1, hxS1, hxF, hscr1⟩ _ => by
            have hj_pad : j < (padBytes K bs).length := by rw [padBytes_length]; exact hjK
            have htk : xs ++ (padBytes K bs).take (K - k) = (xs ++ (padBytes K bs).take j) ++ [bCur] := by
              rw [hj_next, List.take_add_one, List.getElem?_eq_getElem hj_pad, Option.toList_some, List.append_assoc]
            exact ⟨by omega, by rw [htk]; exact recOut_avoid hR1 (by decide), hxA1,
              by rw [hj_next]; exact hxS1, by det_simp [hxF]; omega, rfl, hscr1⟩) le_rfl
      exact det_seq_ex h012 ⟨_, hTl⟩ rfl (by omega) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
  exact det_seq_ex ⟨_, hPre⟩ hLoop rfl (by omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hscr_in⟩ _ ⟨_, hR_out, _, _, _, _, hscr_out⟩ => by
      have htakeK : (padBytes K bs).take K = padBytes K bs := List.take_of_length_le (by rw [padBytes_length])
      simp only [Nat.sub_zero, htakeK] at hR_out
      exact ⟨by simpa only [padBytes, K] using hR_out,
        fun s hs1 hs16 => (hscr_out s hs1 hs16).trans (hscr_in s hs1 hs16).symm⟩)

end ClampedEmitterSpecs

/-! ## 3. `DetB` specs for Stage-(c) raw bit-stream copiers (`copyRaw256Code`, `copyNatCode`) -/

section StageCCopierSpecs

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem fits_src_word {w a S hp outLen : Nat}
    (hlt_hp : a + S / w < hp) (hfd : Fits w (hp + 17 + outLen / w + 1)) :
    Fits w (a + S / w + 1) := by
  refine fits_mono hfd ?_
  generalize outLen / w = qr; generalize a + S / w = r at hlt_hp ⊢; omega

private theorem det_rdK_and_app (o : Nat) (hb : BlockAt p o (rdKCode 4 8 ++ [.bin .and u2 u3 xF]))
    (fp hp a S : Nat) (out : List Bool) (m0 : Nat → Nat) (q0 : Nat) (scr0 : Nat → Nat)
    (hw : 64 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) :
    ∃ g, DetB (spec := spec) w M p o 28
      (fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
        c.data.regs xF = natMask16 ∧ ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s) g
      (fun _ c' => AppendSt17 w fp hp m0 q0 out c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs xF = natMask16 ∧
        c'.data.regs u3 = rdVal w (c'.data.mem (a + S / w)) (c'.data.mem (a + S / w + 1)) (S % w) 32 ∧
        c'.data.regs u2 = (c'.data.regs u3 &&& natMask16) ∧
        ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) 28 := by
  have hR := (rdK_det (spec := spec) (M := M) o 4 8 hb.left a S hw (by decide) (by decide)
    (by decide) hfa hfS).mono'
    (Pre' := fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
      c.data.regs xF = natMask16 ∧ ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
    (Q' := fun _ c' => AppendSt17 w fp hp m0 q0 out c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
      c'.data.regs xF = natMask16 ∧
      c'.data.regs u3 = rdVal w (c'.data.mem (a + S / w)) (c'.data.mem (a + S / w + 1)) (S % w) 32 ∧
      ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s)
    (fun _ hc => ⟨hc.1.2.2.2.1, hc.1.2.2.2.2.1, hc.2.1, hc.2.2.1⟩)
    (fun _ _ ⟨hA, hxA, hxS, hxF, hscr⟩ ⟨hq1, hm1, hK1, hu3⟩ =>
      ⟨appendSt17_keep hA hq1 hm1 hK1, (hK1 xA (by decide)).trans hxA, (hK1 xS (by decide)).trans hxS,
        (hK1 xF (by decide)).trans hxF, by rw [hm1]; exact hu3,
        fun s hs16 => (congrFun hm1 (hp + s)).trans (hscr s hs16)⟩) le_rfl
  have hA : DetB (spec := spec) w M p (o + 27) 1
      (fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
        c.data.regs xF = natMask16 ∧
        c.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 32 ∧
        ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
      (execs [.bin .and u2 u3 xF])
      (fun _ c' => AppendSt17 w fp hp m0 q0 out c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs xF = natMask16 ∧
        c'.data.regs u3 = rdVal w (c'.data.mem (a + S / w)) (c'.data.mem (a + S / w + 1)) (S % w) 32 ∧
        c'.data.regs u2 = (c'.data.regs u3 &&& natMask16) ∧ ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 27) hb.right).mono'
      (fun _ ⟨_, _, _, hxF, _⟩ => by det_simp [hxF]; exact lt_of_le_of_lt Nat.and_le_right (fits_64 hw (by decide)))
      (fun _ _ ⟨hA0, hxA, hxS, hxF, hu3, hscr⟩ _ =>
        ⟨app17_avoid hA0 (by decide), hxA, hxS, hxF, hu3, by det_simp [hxF], hscr⟩) le_rfl
  exact det_seq_ex ⟨_, hR⟩ ⟨_, hA⟩ rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)

private theorem det_tailProbe_app (o : Nat) (hb : BlockAt p o copyNatTailProbe)
    (fp hp a S : Nat) (out : List Bool) (m0 : Nat → Nat) (q0 : Nat) (scr0 : Nat → Nat)
    (hw : 64 ≤ w) (hfa : Fits w (a + S / w + 1)) (hfS : Fits w S) :
    ∃ g, DetB (spec := spec) w M p o 28
      (fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
        ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s) g
      (fun _ c' => AppendSt17 w fp hp m0 q0 out c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
        c'.data.regs u3 = rdVal w (c'.data.mem (a + S / w)) (c'.data.mem (a + S / w + 1)) (S % w) 2 ∧
        c'.data.regs u4 = 0 ∧ ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) 28 := by
  have hR := (rdK_det (spec := spec) (M := M) o 2 1 hb.left a S hw (by decide) (by decide)
    (by decide) hfa hfS).mono'
    (Pre' := fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S ∧
      ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
    (Q' := fun _ c' => AppendSt17 w fp hp m0 q0 out c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S ∧
      c'.data.regs u3 = rdVal w (c'.data.mem (a + S / w)) (c'.data.mem (a + S / w + 1)) (S % w) 2 ∧
      ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s)
    (fun _ hc => ⟨hc.1.2.2.2.1, hc.1.2.2.2.2.1, hc.2.1, hc.2.2.1⟩)
    (fun _ _ ⟨hA, hxA, hxS, hscr⟩ ⟨hq1, hm1, hK1, hu3⟩ =>
      ⟨appendSt17_keep hA hq1 hm1 hK1, (hK1 xA (by decide)).trans hxA, (hK1 xS (by decide)).trans hxS,
        by rw [hm1]; exact hu3, fun s hs16 => (congrFun hm1 (hp + s)).trans (hscr s hs16)⟩) le_rfl
  exact det_seq_ex ⟨_, hR⟩ ⟨_, det_const_u4_zero (spec := spec) (M := M) (o + 27) hb.right hw⟩
    rfl le_rfl (fun _ _ _ _ => trivial)
    (fun _ _ _ _ ⟨hA0, hxA, hxS, hu3, hscr⟩ ⟨hq2, hm2, hK2, hu3', hu4⟩ =>
      ⟨appendSt17_keep hA0 hq2 hm2 hK2, (hK2 xA (by decide)).trans hxA, (hK2 xS (by decide)).trans hxS,
        by rw [hm2]; exact hu3'.trans hu3, hu4, fun s hs16 => (congrFun hm2 (hp + s)).trans (hscr s hs16)⟩)

theorem copyRaw256_det (o : Nat) (hb : BlockAt p o (copyRaw256Code o))
    (fp hp a S0 : Nat) (raw out : List Bool) (m0 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (hlen256 : raw.length = 256) (ha_lt : ∀ i, i < S0 + 256 → a + i / w < hp)
    (hraw : ∀ i (hi : i < 256), sb w m0 a (S0 + i) = raw[i]'(by omega))
    (hfS : Fits w (S0 + 256)) (hfP : Fits w (out.length + 256))
    (hfd : Fits w (hp + 17 + (out.length + 256) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 58
      (fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => AppendSt17 w fp hp m0 q0 (out ++ raw) c' ∧
        KeepScrAll hp c c' ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 256)
      480 := by
  have hw0 : 0 < w := by omega
  refine det_param_ex (fun c => fun s : Nat => c.data.mem (hp + s))
    (fun scr0 c => (AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧
      ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
    (fun _ hc => ⟨hc, fun _ _ => rfl⟩) (fun scr0 => ?_)
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := 8 - k
    k ≤ 8 ∧ AppendSt17 w fp hp m0 q0 (out ++ raw.take (32 * j)) c ∧
    c.data.regs xA = a ∧ c.data.regs xS = S0 + 32 * j ∧
    c.data.regs xF = k ∧ c.data.regs u4 = 0 ∧ ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s
  have hPre : DetB (spec := spec) w M p o 2
      (fun c => (AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧
        ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
      (execs [.const xF 8, .const u4 0]) (fun _ c' => Inv 8 c') 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb.left).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), fits_64 hw (by decide), trivial⟩)
      (fun _ _ ⟨⟨hA, hxA, hxS⟩, hscr⟩ _ => by
        simp only [Inv, Nat.sub_self, Nat.mul_zero, List.take_zero, List.append_nil, Nat.add_zero]
        exact ⟨le_rfl, app17_avoid hA (by decide), hxA, hxS, rfl, rfl, hscr⟩) le_rfl
  have hLoop := det_while_loop (spec := spec) (M := M) (L := 54) (T := 54) (N := 8) (Inv := Inv)
    hb.right rfl (fun _ _ h => h.1)
    (fun _ _ pc' hI => ⟨hI.1, appendSt17_goto pc' hI.2.1, hI.2.2⟩)
    (fun _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4])
    (fun _ _ _ ⟨_, _, _, _, hxF, hu4, _⟩ => by simp [condHolds, hxF, hu4])
    (fun k hk hbB => by
      set j := 8 - (k + 1); have hj_next : 8 - k = j + 1 := by omega
      set S := S0 + 32 * j; set chunk := (raw.drop (32 * j)).take 32
      have hchunk_len : chunk.length = 32 := by simp [chunk, hlen256]; omega
      set g32 := rdVal w (m0 (a + S / w)) (m0 (a + S / w + 1)) (S % w) 32
      have hg32_lt : g32 < 2 ^ 32 := rdVal_lt _ _ _ 32 (by omega)
      have hg32_tb : ∀ (t : Nat) (ht : t < 32), g32.testBit t = chunk[t]'(by omega) := fun t ht => by
        rw [rdVal_sb hw0 m0 a S 32 t (by omega) ht, show S + t = S0 + (32 * j + t) by omega,
          hraw (32 * j + t) (by omega)]; simp [chunk]
      have hR := (rdK_det (spec := spec) (M := M) (o + 3) 4 8 hbB.left a S hw (by decide) (by decide)
        (by decide) (fits_src_word (ha_lt S (by omega)) hfd) (fits_mono hfS (by omega))).mono'
        (Pre' := Inv (k + 1))
        (Q' := fun _ c' => (AppendSt17 w fp hp m0 q0 (out ++ raw.take (32 * j)) c' ∧ c'.data.regs u3 = g32) ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs xF = k + 1 ∧
          ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s)
        (fun _ hc => ⟨hc.2.1.2.2.2.1, hc.2.1.2.2.2.2.1, hc.2.2.1, hc.2.2.2.1⟩)
        (fun c _ ⟨_, hA, hxA, hxS, hxF, _, hscr⟩ ⟨hq', hm', hK', hu3⟩ => by
          have hrd_eq : rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 32 = g32 := by
            apply Nat.eq_of_testBit_eq; intro t; by_cases ht : t < 32
            · rw [rdVal_sb hw0 c.data.mem a S 32 t (by omega) ht, hg32_tb t ht, show S + t = S0 + (32 * j + t) by omega]
              have hsb : sb w c.data.mem a (S0 + (32 * j + t)) = sb w m0 a (S0 + (32 * j + t)) := by
                unfold sb; rw [hA.2.2.2.2.2.2.2.2.1 _ (ha_lt (S0 + (32 * j + t)) (by omega))]
              rw [hsb, hraw (32 * j + t) (by omega)]; simp [chunk]
            · rw [testBit_false_of_lt_pow (rdVal_lt _ _ _ 32 (by omega)) (by omega),
                testBit_false_of_lt_pow hg32_lt (by omega)]
          exact ⟨⟨appendSt17_keep hA hq' hm' hK', hu3.trans hrd_eq⟩, (hK' xA (by decide)).trans hxA,
            (hK' xS (by decide)).trans hxS, (hK' xF (by decide)).trans hxF,
            fun s hs16 => (congrFun hm' (hp + s)).trans (hscr s hs16)⟩) le_rfl
      have hcur_len : (out ++ raw.take (32 * j)).length = out.length + 32 * j := by
        rw [List.length_append, List.length_take, hlen256, Nat.min_eq_left (by omega)]
      have hEm := emitField32_det (spec := spec) (M := M) (o + 30) hbB.right.left fp hp g32 m0 q0
        (out ++ raw.take (32 * j)) chunk hw hg32_lt hchunk_len hg32_tb (fits_mono hfP (by rw [hcur_len]; omega))
        (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show (out ++ raw.take (32 * j)).length ≤ out.length + 256 by rw [hcur_len]; omega); omega))
      have h01 := det_seq_ex
        (Q := fun _ c' => AppendSt17 w fp hp m0 q0 (out ++ raw.take (32 * (j + 1))) c' ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs xF = k + 1 ∧
          ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s)
        ⟨_, hR⟩ ⟨_, hEm⟩ rfl le_rfl (fun _ _ _ h => h.1)
        (fun _ _ _ _ ⟨_, hxA0, hxS0, hxF0, hscr0'⟩ ⟨hA1, hlow17, hK1⟩ => by
          have htk : out ++ raw.take (32 * (j + 1)) = (out ++ raw.take (32 * j)) ++ chunk := by
            rw [show 32 * (j + 1) = 32 * j + 32 by omega, List.take_add, List.append_assoc]
          exact ⟨by rwa [htk], (hK1 xA (by decide) (by decide)).trans hxA0,
            (hK1 xS (by decide) (by decide)).trans hxS0, (hK1 xF (by decide) (by decide)).trans hxF0,
            fun s hs16 => (hlow17 (hp + s) (by omega)).trans (hscr0' s hs16)⟩)
      have hSt : DetB (spec := spec) w M p (o + 49) 8
          (fun c => AppendSt17 w fp hp m0 q0 (out ++ raw.take (32 * (j + 1))) c ∧
            c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xF = k + 1 ∧
            ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
          (execs (const32 u5 ++ [.bin .add xS xS u5, .const u4 1, .bin .sub xF xF u4, .const u4 0]))
          (fun _ c' => Inv k c') 8 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 49) hbB.right.right).mono'
          (fun _ ⟨_, _, hxS, hxF, _⟩ => by
            det_simp [const32, hxS, hxF]
            and_intros <;> first | exact fits_64 hw (by omega) | exact fits_mono hfS (by omega))
          (fun _ _ ⟨hA1, hxA1, hxS, hxF, hscr1⟩ _ =>
            ⟨by omega, by rw [hj_next]; exact app17_avoid hA1 (by decide), hxA1,
              by det_simp [const32, hxS]; omega, by det_simp [const32, hxF]; omega, rfl, hscr1⟩) le_rfl
      exact det_seq_ex h01 ⟨_, hSt⟩ rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
  exact det_seq_ex ⟨_, hPre⟩ hLoop rfl (by omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hscr_in⟩ _ ⟨_, hA_out, hxA_out, hxS_out, _, _, hscr_out⟩ => by
      have htake256 : raw.take 256 = raw := List.take_of_length_le (by omega)
      simp only [Nat.sub_zero, show 32 * 8 = 256 from rfl, htake256] at hA_out hxS_out
      exact ⟨hA_out, fun s hs16 => (hscr_out s hs16).trans (hscr_in s hs16).symm, hxA_out, hxS_out⟩)

private theorem natBody_length_eq (bs : List Bool) :
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega

private theorem natEnc_even_true :
    ∀ (bs : List Bool) (j : Nat) (hj : j < bs.length),
      ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * j]'(by
        rw [List.length_append, natBody_length_eq]; simp; omega) = true
  | [], _, hj => by simp at hj
  | b :: bs, 0, _ => rfl
  | b :: bs, j + 1, hj => by
    have heq : ((b :: bs).flatMap fun x => [true, x]) ++ [false, false] =
        [true, b] ++ ((bs.flatMap fun x => [true, x]) ++ [false, false]) := by simp [List.flatMap_cons]
    simp only [heq]; rw [List.getElem_append_right (by simp)]
    simp only [List.length_cons, List.length_nil, show 2 * (j + 1) - 2 = 2 * j by omega]
    exact natEnc_even_true bs j (by simp only [List.length_cons] at hj; omega)

private theorem natEnc_odd_eq :
    ∀ (bs : List Bool) (j : Nat) (hj : j < bs.length),
      ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * j + 1]'(by
        rw [List.length_append, natBody_length_eq]; simp; omega) = bs[j]'hj
  | [], _, hj => by simp at hj
  | b :: bs, 0, _ => rfl
  | b :: bs, j + 1, hj => by
    have heq : ((b :: bs).flatMap fun x => [true, x]) ++ [false, false] =
        [true, b] ++ ((bs.flatMap fun x => [true, x]) ++ [false, false]) := by simp [List.flatMap_cons]
    simp only [heq]; rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil, show 2 * (j + 1) + 1 - 2 = 2 * j + 1 by omega]
    exact natEnc_odd_eq bs j (by simp only [List.length_cons] at hj; omega)

private theorem natEnc_end0 (bs : List Bool) :
    ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * bs.length]'(by
      rw [List.length_append, natBody_length_eq]; simp) = false := by
  rw [List.getElem_append_right (by rw [natBody_length_eq])]
  rw [getElem_idx_eq [false, false] (show 2 * bs.length - (bs.flatMap fun b => [true, b]).length = 0 by
    rw [natBody_length_eq]; omega) (by rw [natBody_length_eq]; simp)]; rfl

private theorem natEnc_end1 (bs : List Bool) :
    ((bs.flatMap fun b => [true, b]) ++ [false, false])[2 * bs.length + 1]'(by
      rw [List.length_append, natBody_length_eq]; simp) = false := by
  rw [List.getElem_append_right (by rw [natBody_length_eq]; omega)]
  rw [getElem_idx_eq [false, false] (show 2 * bs.length + 1 - (bs.flatMap fun b => [true, b]).length = 1 by
    rw [natBody_length_eq]; omega) (by rw [natBody_length_eq]; simp)]; rfl

private theorem natMask16_testBit (t : Nat) :
    natMask16.testBit t = decide (t < 32 ∧ t % 2 = 0) := by
  by_cases ht : t < 32
  · match t, ht with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
    | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
    | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => decide
    | n + 32, h => omega
  · rw [testBit_false_of_lt_pow (by decide : natMask16 < 2 ^ 32) (by omega)]; simp [ht]

private theorem probe16_natMask {w a S : Nat} {mem : Nat → Nat} (hw0 : 0 < w) (hw32 : 32 ≤ w)
    (n : Nat) (S0 j : Nat) (hS : S = S0 + 2 * j)
    (hbs : ∀ i (hi : i < (BitCodec.encode n).length), sb w mem a (S0 + i) =
      (BitCodec.encode n)[i]'hi) :
    (j + 16 ≤ (natToBits n).length →
      (rdVal w (mem (a + S / w)) (mem (a + S / w + 1)) (S % w) 32 &&& natMask16) = natMask16) ∧
    (j ≤ (natToBits n).length → (natToBits n).length < j + 16 →
      (rdVal w (mem (a + S / w)) (mem (a + S / w + 1)) (S % w) 32 &&& natMask16) < natMask16) := by
  have henc_eq : BitCodec.encode n = ((natToBits n).flatMap fun b => [true, b]) ++ [false, false] := rfl
  have henc_len : (BitCodec.encode n).length = 2 * (natToBits n).length + 2 := by
    rw [henc_eq, List.length_append, natBody_length_eq]; simp
  constructor
  · intro hj16; apply Nat.eq_of_testBit_eq; intro t; rw [Nat.testBit_and, natMask16_testBit]
    by_cases ht : t < 32 ∧ t % 2 = 0
    · simp only [ht, and_self, decide_true, Bool.and_true]
      rw [rdVal_sb hw0 mem a S 32 t hw32 ht.1, hS, show S0 + 2 * j + t = S0 + 2 * (j + t / 2) by omega,
        hbs (2 * (j + t / 2)) (by rw [henc_len]; omega)]
      simp only [henc_eq]; exact natEnc_even_true (natToBits n) (j + t / 2) (by omega)
    · simp [ht]
  · intro hjle hjlt; apply lt_of_le_of_ne Nat.and_le_right; intro heq
    set r := (natToBits n).length - j; have hr : r < 16 := by omega
    have hbit := congrArg (fun v => v.testBit (2 * r)) heq
    rw [Nat.testBit_and, natMask16_testBit] at hbit
    have hr_ev : 2 * r < 32 ∧ (2 * r) % 2 = 0 := by omega
    simp only [hr_ev, and_self, decide_true, Bool.and_true] at hbit
    rw [rdVal_sb hw0 mem a S 32 (2 * r) hw32 (by omega), hS,
      show S0 + 2 * j + 2 * r = S0 + 2 * (natToBits n).length by omega,
      hbs (2 * (natToBits n).length) (by rw [henc_len]; omega)] at hbit
    simp only [henc_eq] at hbit; rw [natEnc_end0 (natToBits n)] at hbit; exact Bool.false_ne_true hbit

theorem copyNat_det (o : Nat) (hb : BlockAt p o (copyNatCode o))
    (fp hp a S0 n : Nat) (out : List Bool) (m0 : Nat → Nat) (q0 : Nat) (hw : 64 ≤ w)
    (ha_lt : ∀ i, i < S0 + (BitCodec.encode n).length → a + i / w < hp)
    (hbits_in : ∀ i (hi : i < (BitCodec.encode n).length),
      sb w m0 a (S0 + i) = (BitCodec.encode n)[i]'hi)
    (hfS : Fits w (S0 + (BitCodec.encode n).length))
    (hfP : Fits w (out.length + (BitCodec.encode n).length))
    (hfd : Fits w (hp + 17 + (out.length + (BitCodec.encode n).length) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 187
      (fun c => AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0)
      g
      (fun c c' => AppendSt17 w fp hp m0 q0 (out ++ BitCodec.encode n) c' ∧
        KeepScrAll hp c c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S0 + (BitCodec.encode n).length)
      (54 * ((natToBits n).length / 16) + 810) := by
  have hw0 : 0 < w := by omega
  have hw32 : 32 ≤ w := by omega
  refine det_param_ex (fun c => fun s : Nat => c.data.mem (hp + s))
    (fun scr0 c => (AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧
      ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
    (fun _ hc => ⟨hc, fun _ _ => rfl⟩) (fun scr0 => ?_)
  set nb := natToBits n; set Mlen := nb.length; set encN := BitCodec.encode n
  have henc_eq : encN = (nb.flatMap fun b => [true, b]) ++ [false, false] := rfl
  have henc_len : encN.length = 2 * Mlen + 2 := by rw [henc_eq, List.length_append, natBody_length_eq]; rfl
  set Q := Mlen / 16; set R := Mlen % 16
  let FastInv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let q := Q - k; let S := S0 + 32 * q
    k ≤ Q ∧ AppendSt17 w fp hp m0 q0 (out ++ encN.take (32 * q)) c ∧
    c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xF = natMask16 ∧
    c.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 32 ∧
    c.data.regs u2 = (c.data.regs u3 &&& natMask16) ∧ ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s
  have hM0 : DetB (spec := spec) w M p o 10
      (fun c => (AppendSt17 w fp hp m0 q0 out c ∧ c.data.regs xA = a ∧ c.data.regs xS = S0) ∧
        ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s) (execs loadNatMask16)
      (fun _ c' => AppendSt17 w fp hp m0 q0 out c' ∧ c'.data.regs xA = a ∧
        c'.data.regs xS = S0 ∧ c'.data.regs xF = natMask16 ∧ ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) 10 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) loadNatMask16 o hb.left.left).mono'
      (fun _ _ => by det_simp [loadNatMask16]; and_intros <;> exact fits_64 hw (by decide))
      (fun _ _ ⟨⟨hA, hxA, hxS⟩, hscr⟩ _ =>
        ⟨app17_avoid hA (by decide), by det_simp [loadNatMask16, hxA], by det_simp [loadNatMask16, hxS],
          by det_simp [loadNatMask16, natMask16], hscr⟩) le_rfl
  have hPre := det_seq_ex (Q := fun _ c' => FastInv Q c') ⟨_, hM0⟩
    (det_rdK_and_app (spec := spec) (M := M) (o + 10) hb.left.right fp hp a S0 out m0 q0 scr0 hw
      (fits_src_word (ha_lt S0 (by rw [henc_len]; omega)) hfd) (fits_mono hfS (by omega)))
    rfl le_rfl (fun _ _ _ h => h)
    (fun _ _ _ _ _ ⟨hA, hxA, hxS, hxF, hu3, hu2, hscr⟩ => by
      simp only [FastInv, Nat.sub_self, Nat.mul_zero, List.take_zero, List.append_nil, Nat.add_zero]
      exact ⟨le_rfl, hA, hxA, hxS, hxF, hu3, hu2, hscr⟩)
  have hFast := det_while_loop (spec := spec) (w := w) (M := M) (L := 52) (T := 52) (N := Q) (Inv := FastInv)
    hb.right.left rfl (fun _ _ h => h.1)
    (fun _ _ pc' hI => ⟨hI.1, appendSt17_goto pc' hI.2.1, hI.2.2⟩)
    (fun c ⟨_, hA, _, _, hxF, hu3, hu2, _⟩ => by
      simp only [Nat.sub_zero] at hu3
      have hbs_c : ∀ i (hi : i < encN.length), sb w c.data.mem a (S0 + i) = encN[i]'hi := fun i hi => by
        unfold sb; rw [hA.2.2.2.2.2.2.2.2.1 _ (ha_lt (S0 + i) (by omega))]; exact hbits_in i hi
      have hlt := (probe16_natMask (a := a) (S := S0 + 32 * Q) hw0 hw32 n S0 (16 * Q) (by omega) hbs_c).2
        (by dsimp [Q, Mlen, nb]; omega) (by dsimp [Q, Mlen, nb]; omega)
      simp [condHolds, hu2, hu3, hxF, hlt])
    (fun k c hk ⟨_, hA, _, _, hxF, hu3, hu2, _⟩ => by
      have hbs_c : ∀ i (hi : i < encN.length), sb w c.data.mem a (S0 + i) = encN[i]'hi := fun i hi => by
        unfold sb; rw [hA.2.2.2.2.2.2.2.2.1 _ (ha_lt (S0 + i) (by omega))]; exact hbits_in i hi
      have heq := (probe16_natMask (a := a) (S := S0 + 32 * (Q - (k + 1))) hw0 hw32 n S0
        (16 * (Q - (k + 1))) (by omega) hbs_c).1 (by dsimp [Q, Mlen, nb] at hk ⊢; omega)
      simp [condHolds, hu2, hu3, hxF, heq])
    (fun k hk hbFB => by
      set q := Q - (k + 1); have hq_next : Q - k = q + 1 := by omega
      have h32q_le : 32 * (q + 1) ≤ 2 * Mlen := by omega
      set S := S0 + 32 * q; set S' := S0 + 32 * (q + 1); set chunk := (encN.drop (32 * q)).take 32
      have hchunk_len : chunk.length = 32 := by simp [chunk, henc_len]; omega
      have hbFB_mid : BlockAt p (o + 58)
          ((const32 u5 ++ [.bin .add xS xS u5]) ++ (rdKCode 4 8 ++ [.bin .and u2 u3 xF])) := by
        have hbR : BlockAt p (o + 58)
            (const32 u5 ++ ([.bin .add xS xS u5] ++ (rdKCode 4 8 ++ [.bin .and u2 u3 xF]))) := by
          simpa [copyNatFastBody, emitField32Code, wrCode, ← Nat.add_assoc] using hbFB.right
        simpa only [List.append_assoc] using hbR
      refine detParamWit (fun c => c.data.mem) fun mc ⟨c_wit, hc_wit, hm_wit⟩ => ?_
      subst hm_wit
      set g32 := rdVal w (c_wit.data.mem (a + S / w)) (c_wit.data.mem (a + S / w + 1)) (S % w) 32
      have hcur_len : (out ++ encN.take (32 * q)).length = out.length + 32 * q := by
        rw [List.length_append, List.length_take, henc_len, Nat.min_eq_left (by omega)]
      have hg32_bits : ∀ t (ht : t < 32), g32.testBit t = chunk[t]'(by omega) := fun t ht => by
        rw [rdVal_sb hw0 c_wit.data.mem a S 32 t (by omega) ht]
        have hsb : sb w c_wit.data.mem a (S + t) = sb w m0 a (S + t) := by
          unfold sb; rw [hc_wit.2.1.2.2.2.2.2.2.2.2.1 _ (ha_lt (S + t) (by rw [henc_len]; omega))]
        rw [hsb, show S + t = S0 + (32 * q + t) by omega, hbits_in (32 * q + t) (by rw [henc_len]; omega)]; simp [chunk]
      have hEm := (emitField32_det (spec := spec) (M := M) (o + 39) hbFB.left fp hp g32 m0 q0
        (out ++ encN.take (32 * q)) chunk hw (rdVal_lt _ _ _ 32 (by omega)) hchunk_len hg32_bits
        (fits_mono hfP (by rw [hcur_len, henc_len]; omega))
        (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show (out ++ encN.take (32 * q)).length ≤ out.length + encN.length by rw [hcur_len, henc_len]; omega); omega))).mono'
        (Pre' := fun c => FastInv (k + 1) c ∧ c.data.mem = c_wit.data.mem)
        (Q' := fun _ c' => AppendSt17 w fp hp m0 q0 (out ++ encN.take (32 * (q + 1))) c' ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ c'.data.regs xF = natMask16 ∧
          ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s)
        (fun _ ⟨hI, hm⟩ => ⟨hI.2.1, by rw [hI.2.2.2.2.2.1, hm]⟩)
        (fun _ _ ⟨⟨_, _, hxA, hxS, hxF, _, _, hscr⟩, _⟩ ⟨hA1, hlow17, hK1⟩ => by
          have htk : out ++ encN.take (32 * (q + 1)) = (out ++ encN.take (32 * q)) ++ chunk := by
            rw [show 32 * (q + 1) = 32 * q + 32 by omega, List.take_add, List.append_assoc]
          exact ⟨by rwa [htk], (hK1 xA (by decide) (by decide)).trans hxA,
            (hK1 xS (by decide) (by decide)).trans hxS, (hK1 xF (by decide) (by decide)).trans hxF,
            fun s hs16 => (hlow17 (hp + s) (by omega)).trans (hscr s hs16)⟩) le_rfl
      have hAdv : DetB (spec := spec) w M p (o + 58) 5
          (fun c => AppendSt17 w fp hp m0 q0 (out ++ encN.take (32 * (q + 1))) c ∧
            c.data.regs xA = a ∧ c.data.regs xS = S ∧ c.data.regs xF = natMask16 ∧
            ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
          (execs (const32 u5 ++ [.bin .add xS xS u5]))
          (fun _ c' => AppendSt17 w fp hp m0 q0 (out ++ encN.take (32 * (q + 1))) c' ∧
            c'.data.regs xA = a ∧ c'.data.regs xS = S' ∧ c'.data.regs xF = natMask16 ∧
            ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) 5 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 58) hbFB_mid.left).mono'
          (fun _ ⟨_, _, hxS, _, _⟩ => by
            det_simp [const32, hxS]
            and_intros <;> first | exact fits_64 hw (by decide) | exact fits_mono hfS (by rw [henc_len]; omega))
          (fun _ _ ⟨hA, hxA, hxS, hxF, hscr⟩ _ =>
            ⟨app17_avoid hA (by decide), by det_simp [const32, hxA], by det_simp [const32, hxS, S', S]; omega,
              by det_simp [const32, hxF], hscr⟩) le_rfl
      exact det_seq_ex (det_seq_ex ⟨_, hEm⟩ ⟨_, hAdv⟩ rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
        (det_rdK_and_app (spec := spec) (M := M) (o + 63) hbFB_mid.right fp hp a S'
          (out ++ encN.take (32 * (q + 1))) m0 q0 scr0 hw
          (fits_src_word (ha_lt S' (by rw [henc_len]; omega)) hfd) (fits_mono hfS (by rw [henc_len]; omega)))
        rfl le_rfl (fun _ _ _ h => h)
        (fun _ _ _ _ _ ⟨hA, hxA, hxS, hxF, hu3, hu2, hscr⟩ => by
          dsimp only [S'] at hxS hu3; rw [← hq_next] at *; exact ⟨by omega, hA, hxA, hxS, hxF, hu3, hu2, hscr⟩))
  let TailInv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let idx := 16 * Q + (R - k); let S := S0 + 2 * idx
    k ≤ R ∧ AppendSt17 w fp hp m0 q0 (out ++ encN.take (2 * idx)) c ∧
    c.data.regs xA = a ∧ c.data.regs xS = S ∧
    c.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 2 ∧
    c.data.regs u4 = 0 ∧ ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s
  have hTPre : ∃ g, DetB (spec := spec) w M p (o + 92) 28 (FastInv 0) g (fun _ c' => TailInv R c') 28 := by
    set S1 := S0 + 32 * Q
    obtain ⟨g, hg⟩ := det_tailProbe_app (spec := spec) (M := M) (o + 92) hb.right.right.left fp hp a S1
      (out ++ encN.take (32 * Q)) m0 q0 scr0 hw
      (fits_src_word (ha_lt S1 (by rw [henc_len]; omega)) hfd) (fits_mono hfS (by rw [henc_len]; omega))
    exact ⟨g, hg.mono' (fun _ hc => by simp only [FastInv, Nat.sub_zero] at hc; exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.2.2⟩)
      (fun _ _ _ ⟨hA, hxA, hxS, hu3, hu4, hscr⟩ => by
        simp only [TailInv, Nat.sub_self, Nat.add_zero, show 2 * (16 * Q) = 32 * Q by omega]
        exact ⟨le_rfl, hA, hxA, hxS, hu3, hu4, hscr⟩) le_rfl⟩
  have hrd2_val : ∀ (idx : Nat) (mem : Nat → Nat), idx ≤ Mlen → (∀ x < hp, mem x = m0 x) →
      rdVal w (mem (a + (S0 + 2 * idx) / w)) (mem (a + (S0 + 2 * idx) / w + 1)) ((S0 + 2 * idx) % w) 2 =
        if h : idx < Mlen then 1 + 2 * (nb[idx]'h).toNat else 0 := by
    intro idx mem hidx hlow_m
    have hlt4 := rdVal_lt (w := w) (mem (a + (S0 + 2 * idx) / w)) (mem (a + (S0 + 2 * idx) / w + 1)) ((S0 + 2 * idx) % w) 2 (by omega)
    have htb0 := rdVal_sb hw0 mem a (S0 + 2 * idx) 2 0 (by omega) (by omega)
    have htb1 := rdVal_sb hw0 mem a (S0 + 2 * idx) 2 1 (by omega) (by omega)
    have hsb0 : sb w mem a (S0 + 2 * idx + 0) = encN[2 * idx]'(by rw [henc_len]; omega) := by
      rw [Nat.add_zero]; unfold sb; rw [hlow_m _ (ha_lt (S0 + 2 * idx) (by rw [henc_len]; omega))]; exact hbits_in (2 * idx) (by rw [henc_len]; omega)
    have hsb1 : sb w mem a (S0 + 2 * idx + 1) = encN[2 * idx + 1]'(by rw [henc_len]; omega) := by
      rw [show S0 + 2 * idx + 1 = S0 + (2 * idx + 1) by omega]
      unfold sb; rw [hlow_m _ (ha_lt (S0 + (2 * idx + 1)) (by rw [henc_len]; omega))]; exact hbits_in (2 * idx + 1) (by rw [henc_len]; omega)
    rw [hsb0] at htb0; rw [hsb1] at htb1; split_ifs with hlt
    · simp only [henc_eq] at htb0 htb1; rw [natEnc_even_true nb idx hlt] at htb0; rw [natEnc_odd_eq nb idx hlt] at htb1
      apply Nat.eq_of_testBit_eq; intro t; by_cases ht2 : t < 2
      · match t, ht2 with
        | 0, _ => rw [htb0]; cases nb[idx]'hlt <;> decide
        | 1, _ => rw [htb1]; cases nb[idx]'hlt <;> decide
        | t' + 2, h => omega
      · rw [testBit_false_of_lt_pow hlt4 (by omega),
          testBit_false_of_lt_pow (by cases nb[idx]'hlt <;> decide : 1 + 2 * (nb[idx]'hlt).toNat < 2 ^ 2) (by omega)]
    · obtain rfl : idx = Mlen := by omega
      simp only [henc_eq] at htb0 htb1; rw [natEnc_end0 nb] at htb0; rw [natEnc_end1 nb] at htb1
      apply Nat.eq_of_testBit_eq; intro t; by_cases ht2 : t < 2
      · match t, ht2 with | 0, _ => rw [htb0]; rfl | 1, _ => rw [htb1]; rfl | t' + 2, h => omega
      · rw [testBit_false_of_lt_pow hlt4 (by omega)]; simp
  have hR_lt16 : R < 16 := Nat.mod_lt _ (by decide)
  have hTail := det_while_loop (spec := spec) (w := w) (M := M) (L := 46) (T := 46) (N := R) (Inv := TailInv)
    hb.right.right.right.left rfl (fun _ _ h => h.1)
    (fun _ _ pc' hI => ⟨hI.1, appendSt17_goto pc' hI.2.1, hI.2.2⟩)
    (fun c ⟨_, hA, _, _, hu3, hu4, _⟩ => by
      have hidx_M : 16 * Q + (R - 0) = Mlen := by omega
      rw [hidx_M, hrd2_val Mlen c.data.mem le_rfl hA.2.2.2.2.2.2.2.2.1] at hu3; simp [condHolds, hu3, hu4])
    (fun k c hk ⟨_, hA, _, _, hu3, hu4, _⟩ => by
      set idx := 16 * Q + (R - (k + 1)); have hlt_M : idx < Mlen := by omega
      rw [hrd2_val idx c.data.mem (le_of_lt hlt_M) hA.2.2.2.2.2.2.2.2.1] at hu3
      simp only [hlt_M, ↓reduceDIte] at hu3; simp [condHolds, hu3, hu4])
    (fun k hk hbTB => by
      set idx := 16 * Q + (R - (k + 1)); have hidx_lt : idx < Mlen := by omega
      have hidx_next : 16 * Q + (R - k) = idx + 1 := by omega
      set S := S0 + 2 * idx; set S' := S0 + 2 * (idx + 1); set chunk := (encN.drop (2 * idx)).take 2
      have hchunk_len : chunk.length = 2 := by simp [chunk, henc_len]; omega
      set g2 := 1 + 2 * (nb[idx]'hidx_lt).toNat
      have hg2_lt : g2 < 2 ^ 2 := by dsimp [g2]; cases nb[idx]'hidx_lt <;> decide
      have hg2_bits : ∀ t (ht : t < 2), g2.testBit t = chunk[t]'(by omega) := fun t ht => by
        have hc0 : chunk[0]'(by omega) = true := by simp only [chunk, List.getElem_take, List.getElem_drop, Nat.add_zero, henc_eq]; exact natEnc_even_true nb idx hidx_lt
        have hc1 : chunk[1]'(by omega) = nb[idx]'hidx_lt := by simp only [chunk, List.getElem_take, List.getElem_drop, henc_eq]; exact natEnc_odd_eq nb idx hidx_lt
        match t, ht with
        | 0, _ => rw [hc0]; dsimp [g2]; cases nb[idx]'hidx_lt <;> decide
        | 1, _ => rw [hc1]; dsimp [g2]; cases nb[idx]'hidx_lt <;> decide
        | t' + 2, h => omega
      have hcur_len : (out ++ encN.take (2 * idx)).length = out.length + 2 * idx := by
        rw [List.length_append, List.length_take, henc_len, Nat.min_eq_left (by omega)]
      have hEm2 := (emitField17_det (spec := spec) (M := M) (o + 121) 2 hbTB.left fp hp g2 m0 q0
        (out ++ encN.take (2 * idx)) chunk hw (by omega) (by omega) hg2_lt hchunk_len hg2_bits
        (fits_mono hfP (by rw [hcur_len, henc_len]; omega))
        (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show (out ++ encN.take (2 * idx)).length ≤ out.length + encN.length by rw [hcur_len, henc_len]; omega); omega))).mono'
        (Pre' := TailInv (k + 1))
        (Q' := fun _ c' => AppendSt17 w fp hp m0 q0 (out ++ encN.take (2 * (idx + 1))) c' ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S ∧ ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s)
        (fun c hc => ⟨hc.2.1, by rw [hc.2.2.2.2.1, hrd2_val idx c.data.mem (le_of_lt hidx_lt) hc.2.1.2.2.2.2.2.2.2.2.1]; simp [hidx_lt, g2]⟩)
        (fun _ _ ⟨_, _, hxA, hxS, _, _, hscr⟩ ⟨hA1, hlow17, hK1⟩ => by
          have htk : out ++ encN.take (2 * (idx + 1)) = (out ++ encN.take (2 * idx)) ++ chunk := by
            rw [show 2 * (idx + 1) = 2 * idx + 2 by omega, List.take_add, List.append_assoc]
          exact ⟨by rwa [htk], (hK1 xA (by decide) (by decide)).trans hxA,
            (hK1 xS (by decide) (by decide)).trans hxS, fun s hs16 => (hlow17 (hp + s) (by omega)).trans (hscr s hs16)⟩) le_rfl
      have hAdv2 : DetB (spec := spec) w M p (o + 137) 2
          (fun c => AppendSt17 w fp hp m0 q0 (out ++ encN.take (2 * (idx + 1))) c ∧
            c.data.regs xA = a ∧ c.data.regs xS = S ∧ ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
          (execs [.const u4 2, .bin .add xS xS u4])
          (fun _ c' => AppendSt17 w fp hp m0 q0 (out ++ encN.take (2 * (idx + 1))) c' ∧
            c'.data.regs xA = a ∧ c'.data.regs xS = S' ∧ ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) 2 :=
        (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 137) hbTB.right.left).mono'
          (fun _ ⟨_, _, hxS, _⟩ => by det_simp [hxS]; exact ⟨fits_64 hw (by decide), fits_mono hfS (by rw [henc_len]; omega)⟩)
          (fun _ _ ⟨hA, hxA, hxS, hscr⟩ _ => ⟨app17_avoid hA (by decide), hxA, by det_simp [hxS, S', S]; omega, hscr⟩) le_rfl
      exact det_seq_ex (det_seq_ex ⟨_, hEm2⟩ ⟨_, hAdv2⟩ rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
        (det_tailProbe_app (spec := spec) (M := M) (o + 139) hbTB.right.right fp hp a S'
          (out ++ encN.take (2 * (idx + 1))) m0 q0 scr0 hw
          (fits_src_word (ha_lt S' (by rw [henc_len]; omega)) hfd) (fits_mono hfS (by rw [henc_len]; omega)))
        rfl le_rfl (fun _ _ _ h => h)
        (fun _ _ _ _ _ ⟨hA, hxA, hxS, hu3, hu4, hscr⟩ => by
          dsimp only [S'] at hxS hu3; rw [← hidx_next] at *; exact ⟨by omega, hA, hxA, hxS, hu3, hu4, hscr⟩))
  have hEnd : ∃ g, DetB (spec := spec) w M p (o + 168) 19 (TailInv 0) g
      (fun _ c' => AppendSt17 w fp hp m0 q0 (out ++ encN) c' ∧
        (∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + encN.length) 19 := by
    have hbEnd := hb.right.right.right.right
    have hidx_M : 16 * Q + (R - 0) = Mlen := by omega
    have hcur_len : (out ++ encN.take (2 * Mlen)).length = out.length + 2 * Mlen := by
      rw [List.length_append, List.length_take, henc_len, Nat.min_eq_left (by omega)]
    have hE0 : DetB (spec := spec) w M p (o + 168) 1 (TailInv 0) (execs [.const u3 0])
        (fun _ c' => (AppendSt17 w fp hp m0 q0 (out ++ encN.take (2 * Mlen)) c' ∧ c'.data.regs u3 = 0) ∧
          c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 2 * Mlen ∧ ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) 1 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 168) hbEnd.left).mono'
        (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
        (fun _ _ hc _ => by
          simp only [TailInv, hidx_M] at hc; obtain ⟨_, hA, hxA, hxS, _, _, hscr⟩ := hc
          exact ⟨⟨app17_avoid hA (by decide), rfl⟩, hxA, hxS, hscr⟩) le_rfl
    have hE1 := emitField17_det (spec := spec) (M := M) (o + 169) 2 hbEnd.right.left fp hp 0 m0 q0
      (out ++ encN.take (2 * Mlen)) [false, false] hw (by omega) (by omega) (by decide) rfl
      (fun t ht => by match t, ht with | 0, _ | 1, _ => rfl | t' + 2, h => omega)
      (fits_mono hfP (by rw [hcur_len, henc_len]; omega))
      (fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show (out ++ encN.take (2 * Mlen)).length ≤ out.length + encN.length by rw [hcur_len, henc_len]; omega); omega))
    have hE2 : DetB (spec := spec) w M p (o + 185) 2
        (fun c => AppendSt17 w fp hp m0 q0 ((out ++ encN.take (2 * Mlen)) ++ [false, false]) c ∧
          c.data.regs xA = a ∧ c.data.regs xS = S0 + 2 * Mlen ∧ ∀ s, s < 16 → c.data.mem (hp + s) = scr0 s)
        (execs [.const u4 2, .bin .add xS xS u4])
        (fun _ c' => AppendSt17 w fp hp m0 q0 (out ++ encN) c' ∧
          (∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s) ∧ c'.data.regs xA = a ∧ c'.data.regs xS = S0 + encN.length) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) _ (o + 185) hbEnd.right.right).mono'
        (fun _ ⟨_, _, hxS, _⟩ => by det_simp [hxS]; exact ⟨fits_64 hw (by decide), fits_mono hfS (by rw [henc_len]; omega)⟩)
        (fun _ _ ⟨hA1, hxA1, hxS, hscr1⟩ _ => by
          have htk_end : (out ++ encN.take (2 * Mlen)) ++ [false, false] = out ++ encN := by
            rw [List.append_assoc]; congr 1
            rw [henc_eq, List.take_append_of_le_length (by rw [natBody_length_eq]), List.take_of_length_le (by rw [natBody_length_eq])]
          rw [htk_end] at hA1
          exact ⟨app17_avoid hA1 (by decide), hscr1, hxA1, by det_simp [hxS, henc_len]; omega⟩) le_rfl
    have h01 := det_seq_ex
      (Q := fun _ c' => AppendSt17 w fp hp m0 q0 ((out ++ encN.take (2 * Mlen)) ++ [false, false]) c' ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 + 2 * Mlen ∧ ∀ s, s < 16 → c'.data.mem (hp + s) = scr0 s)
      ⟨_, hE0⟩ ⟨_, hE1⟩ rfl le_rfl (fun _ _ _ h => h.1)
      (fun _ _ _ _ ⟨_, hxA0, hxS0, hscr0'⟩ ⟨hA1, hlow17, hK1⟩ =>
        ⟨hA1, (hK1 xA (by decide) (by decide)).trans hxA0, (hK1 xS (by decide) (by decide)).trans hxS0,
          fun s hs16 => (hlow17 (hp + s) (by omega)).trans (hscr0' s hs16)⟩)
    exact det_seq_ex h01 ⟨_, hE2⟩ rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  have c12 := det_seq_ex hPre hFast rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  have c123 := det_seq_ex c12 hTPre rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  have c1234 := det_seq_ex c123 hTail rfl le_rfl (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  exact det_seq_ex c1234 hEnd rfl (by dsimp only [Q, Mlen, nb]; omega) (fun _ _ _ h => h)
    (fun _ _ _ ⟨_, hscr_in⟩ _ ⟨hA_out, hscr_out, hxA_out, hxS_out⟩ =>
      ⟨hA_out, fun s hs16 => (hscr_out s hs16).trans (hscr_in s hs16).symm, hxA_out, hxS_out⟩)

end StageCCopierSpecs

/-! ## 4. Pure wire & bit-stream decomposition of `e2eEncodeSessionRecord` -/

section WireDecomp

theorem encode_pk_eq (pk : PublicKey) :
    BitCodec.encode pk = pk.bytes.toList.flatMap BitCodec.encode := rfl

theorem encode_idKey_eq (ik : IdentityKey) :
    BitCodec.encode ik = ik.publicKey.bytes.toList.flatMap BitCodec.encode := rfl

theorem encode_privKey_eq (sk : PrivateKey) :
    BitCodec.encode sk = sk.bytes.toList.flatMap BitCodec.encode := rfl

theorem encode_bv256_keyToBytes32 (k : BitVec 256) :
    BitCodec.encode k = (keyToBytes32 k).flatMap BitCodec.encode :=
  (encode_privateKey_keyToBytesVec32 k).symm

theorem keyToBytes32_length (k : BitVec 256) : (keyToBytes32 k).length = 32 := by
  unfold keyToBytes32; rw [List.length_ofFn]

private theorem pk_serialize_eq (pk : PublicKey) :
    pk.serialize = 0x05#8 :: pk.bytes.toList := rfl

private theorem idKey_serialize_eq (ik : IdentityKey) :
    ik.serialize = 0x05#8 :: ik.publicKey.bytes.toList := rfl

private theorem leb_32 : leb 32 = [0x20#8] := by rw [leb_lt128 (by decide)]
private theorem leb_33 : leb 33 = [0x21#8] := by rw [leb_lt128 (by decide)]
private theorem leb_35 : leb 35 = [0x23#8] := by rw [leb_lt128 (by decide)]
private theorem leb_1569 : leb 1569 = [0xa1#8, 0x0c#8] := by
  rw [leb_ge128 (by decide), leb_lt128 (by decide)]

theorem encChainKey_eq (ck : ChainKey) :
    encChainKey ck = u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key) := by
  have hk_ne : keyToBytes32 ck.key ≠ [] := by
    intro h; have := keyToBytes32_length ck.key; simp [h] at this
  have h1 : uint32Field 1 ck.index = u32Fld 0x08#8 ck.index.toNat :=
    uint32Field_eq 1 ck.index (by decide)
  have h2 : bytesField 2 (keyToBytes32 ck.key) = [0x12#8, 0x20#8] ++ keyToBytes32 ck.key := by
    rw [bytesField_eq 2 _ (by decide)]; simp [bytesFld, hk_ne, lenFld, keyToBytes32_length, leb_32]
  simp only [encChainKey, h1, h2]

theorem encChainKey_length (ck : ChainKey) :
    (encChainKey ck).length = 34 + u32FldLen ck.index.toNat := by
  rw [encChainKey_eq, List.length_append, List.length_append, keyToBytes32_length]
  have : (u32Fld 0x08#8 ck.index.toNat).length = u32FldLen ck.index.toNat := by
    unfold u32Fld u32FldLen; split_ifs <;> simp [lebLen, Nat.add_comm]
  rw [this]; simp; omega

theorem encMessageKey_eq (mk : MessageKeyGenerator) :
    lenField 4 (encMessageKey mk) =
      lenFld 0x22#8 (u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed) := by
  rw [lenField_eq 4 _ (by decide)]
  congr 1
  simp only [encMessageKey, uint32Field_eq 1 mk.counter (by decide),
    bytesField_eq 5 mk.seed (by decide)]

theorem encSenderChain_msg_eq (sc : SenderChain) :
    msgField 6 (some (encSenderChain sc)) =
      [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat),
       0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
      ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
      ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
        u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key)) := by
  have hu32_le : u32FldLen sc.chainKey.index.toNat ≤ 6 := by
    unfold u32FldLen; split_ifs
    · omega
    · have := lebLen_u32 sc.chainKey.index.isLt; omega
  have hpk_len : sc.ratchetKey.publicKey.bytes.toList.length = 32 := sc.ratchetKey.publicKey.bytes.2
  have hsk_len : sc.ratchetKey.privateKey.bytes.toList.length = 32 := sc.ratchetKey.privateKey.bytes.2
  have hbf1 : bytesField 1 sc.ratchetKey.publicKey.serialize =
      [0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList := by
    rw [bytesField_eq 1 _ (by decide), pk_serialize_eq]
    simp [bytesFld, lenFld, hpk_len, leb_33]
  have hbf2 : bytesField 2 sc.ratchetKey.privateKey.bytes.toList =
      [0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList := by
    rw [bytesField_eq 2 _ (by decide)]
    simp [bytesFld, lenFld, hsk_len, leb_32]
  have hmf3 : msgField 3 (some (encChainKey sc.chainKey)) =
      [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
        u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key) := by
    rw [msgField_some_eq 3 _ (by decide), lenFld, encChainKey_length,
      Nat.mod_eq_of_lt (by omega : 34 + u32FldLen sc.chainKey.index.toNat < 2 ^ 64),
      leb_lt128 (by omega), encChainKey_eq]
    simp
  have hsc_eq : encSenderChain sc =
      ([0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList) ++
      ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
      ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
        u32Fld 0x08#8 sc.chainKey.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key)) := by
    simp only [encSenderChain, hbf1, hbf2, hmf3, List.append_assoc]
  have hsc_len : (encSenderChain sc).length = 105 + u32FldLen sc.chainKey.index.toNat := by
    rw [hsc_eq]
    have : (u32Fld 0x08#8 sc.chainKey.index.toNat).length = u32FldLen sc.chainKey.index.toNat := by
      unfold u32Fld u32FldLen; split_ifs <;> simp [lebLen, Nat.add_comm]
    simp only [List.length_append, List.length_cons, List.length_nil, hpk_len, hsk_len,
      keyToBytes32_length, this]
    omega
  rw [msgField_some_eq 6 _ (by decide), lenFld, hsc_len,
    Nat.mod_eq_of_lt (by omega : 105 + u32FldLen sc.chainKey.index.toNat < 2 ^ 64),
    leb_lt128 (by omega), hsc_eq]
  simp [List.append_assoc]

theorem encReceiverChain_eq (rc : ReceiverChain) :
    lenField 7 (encReceiverChain rc) =
      lenFld 0x3a#8
        (([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++
         (match rc.chainKey with
          | none => []
          | some ck =>
            [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
              u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)) ++
         (rc.messageKeys.map fun mk =>
            lenFld 0x22#8 (u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed)).flatten) := by
  rw [lenField_eq 7 _ (by decide)]
  congr 1
  have hsrk_len : rc.senderRatchetKey.bytes.toList.length = 32 := rc.senderRatchetKey.bytes.2
  have hbf1 : bytesField 1 rc.senderRatchetKey.serialize =
      [0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList := by
    rw [bytesField_eq 1 _ (by decide), pk_serialize_eq]
    simp [bytesFld, lenFld, hsrk_len, leb_33]
  have hck : msgField 3 (rc.chainKey.map encChainKey) =
      match rc.chainKey with
      | none => []
      | some ck =>
        [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
          u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key) := by
    cases rc.chainKey with
    | none => rfl
    | some ck =>
      have hu32_le : u32FldLen ck.index.toNat ≤ 6 := by
        unfold u32FldLen; split_ifs
        · omega
        · have := lebLen_u32 ck.index.isLt; omega
      simp only [Option.map_some]
      rw [msgField_some_eq 3 _ (by decide), lenFld, encChainKey_length,
        Nat.mod_eq_of_lt (by omega : 34 + u32FldLen ck.index.toNat < 2 ^ 64),
        leb_lt128 (by omega), encChainKey_eq]
      simp
  have hmks : (rc.messageKeys.map fun mk => lenField 4 (encMessageKey mk)) =
      rc.messageKeys.map fun mk =>
        lenFld 0x22#8 (u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed) := by
    apply List.map_congr_left; intro mk _; exact encMessageKey_eq mk
  simp only [encReceiverChain, hbf1, hck, hmks]

private theorem u8Vec_toList_eq (K : Nat) (bs : List UInt8) :
    (u8Vec K bs).toList = (ofU8 bs).take K ++ List.replicate (K - (ofU8 bs).length) 0#8 := by
  simp only [u8Vec, fitVec, List.Vector.toList_mk, List.take_append, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le K (ofU8 bs).length)]

private theorem uint32_ofNat_toNat (u : UInt32) : (BitVec.ofNat 32 u.toNat).toNat = u.toNat := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt u.toBitVec.isLt

theorem encodeRecordUnderExtras_e2e_eq {ℓ : Nat} {Pt : Type}
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes) :
    encodeRecordUnderExtras (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g =
      let st := g.session
      let isB := partyToBool g.party
      let ek32 := (ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8
      let kem1568 := (ofU8 hdr.2.2.2.2.2).take 1568 ++
        List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8
      let spkU := hdr.2.2.1.toNat
      let pqspkU := hdr.2.2.2.2.1.toNat
      let opkOpt := hdr.2.2.2.1.map UInt32.toNat
      let remReg := if isB then bobRemoteRegId.toNat else regIdB.toNat
      let locReg := if isB then regIdB.toNat else regIdA.toNat
      lenFld 0x0a#8
        (u32Fld 0x08#8 st.sessionVersion.toNat ++
         ([0x12#8, 0x21#8, 0x05#8] ++ st.localIdentity.publicKey.bytes.toList) ++
         (match st.remoteIdentity with
          | none => []
          | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList) ++
         ([0x22#8, 0x20#8] ++ keyToBytes32 st.rootKey) ++
         u32Fld 0x28#8 st.previousCounter.toNat ++
         (match st.senderChain with
          | none => []
          | some sc =>
            [0x32#8, BitVec.ofNat 8 (105 + u32FldLen sc.chainKey.index.toNat),
             0x0a#8, 0x21#8, 0x05#8] ++ sc.ratchetKey.publicKey.bytes.toList ++
            ([0x12#8, 0x20#8] ++ sc.ratchetKey.privateKey.bytes.toList) ++
            ([0x1a#8, BitVec.ofNat 8 (34 + u32FldLen sc.chainKey.index.toNat)] ++
              u32Fld 0x08#8 sc.chainKey.index.toNat ++
              ([0x12#8, 0x20#8] ++ keyToBytes32 sc.chainKey.key))) ++
         (st.receiverChains.map fun rc =>
            lenFld 0x3a#8
              (([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++
               (match rc.chainKey with
                | none => []
                | some ck =>
                  [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++
                    u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)) ++
               (rc.messageKeys.map fun mk =>
                  lenFld 0x22#8
                    (u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed)).flatten)).flatten ++
         (if st.pendingPreKey then
            if isB then
              [0x4a#8, 0x23#8, 0x12#8, 0x21#8, 0x05#8] ++ ek32
            else
              let opkB := match opkOpt with | none => [] | some u => 0x08#8 :: leb u
              let spkB := i32Fld 0x18#8 spkU
              [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++
                opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
          else []) ++
         u32Fld 0x50#8 remReg ++
         u32Fld 0x58#8 locReg ++
         ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
         (if st.pendingPreKey && !isB then
            lenFld 0x72#8
              (u32Fld 0x08#8 pqspkU ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568))
          else []) ++
         bytesFld 0x7a#8 st.pqRatchetState) := by
  rw [encodeRecordUnderExtras, msgField_some_eq 1 _ (by decide)]; congr 1
  unfold encStateUnderExtras
  set ek32 := (ofU8 hdr.2.1).take 32 ++ List.replicate (32 - (ofU8 hdr.2.1).length) 0#8
  set kem1568 := (ofU8 hdr.2.2.2.2.2).take 1568 ++ List.replicate (1568 - (ofU8 hdr.2.2.2.2.2).length) 0#8
  have hek_len : ek32.length = 32 := by simp only [ek32, List.length_append, List.length_take, List.length_replicate]; omega
  have hkem_len : kem1568.length = 1568 := by simp only [kem1568, List.length_append, List.length_take, List.length_replicate]; omega
  have hf2 : bytesField 2 g.session.localIdentity.serialize = [0x12#8, 0x21#8, 0x05#8] ++ g.session.localIdentity.publicKey.bytes.toList := by
    rw [bytesField_eq 2 _ (by decide), idKey_serialize_eq]; simp [bytesFld, lenFld, leb_33]
  have hf3 : bytesField 3 ((g.session.remoteIdentity.map IdentityKey.serialize).getD []) =
      match g.session.remoteIdentity with | none => [] | some r => [0x1a#8, 0x21#8, 0x05#8] ++ r.publicKey.bytes.toList := by
    cases g.session.remoteIdentity with
    | none => simp [bytesField]
    | some r => simp only [Option.map_some, Option.getD_some]; rw [bytesField_eq 3 _ (by decide), idKey_serialize_eq]; simp [bytesFld, lenFld, leb_33]
  have hf4 : bytesField 4 (keyToBytes32 g.session.rootKey) = [0x22#8, 0x20#8] ++ keyToBytes32 g.session.rootKey := by
    have hrk_ne : keyToBytes32 g.session.rootKey ≠ [] := fun h => by have := keyToBytes32_length g.session.rootKey; simp [h] at this
    rw [bytesField_eq 4 _ (by decide)]; simp [bytesFld, hrk_ne, lenFld, keyToBytes32_length, leb_32]
  have hf6 : msgField 6 (g.session.senderChain.map encSenderChain) = match g.session.senderChain with | none => [] | some sc => msgField 6 (some (encSenderChain sc)) := by
    cases g.session.senderChain <;> rfl
  have hf7 : (g.session.receiverChains.map fun c => lenField 7 (encReceiverChain c)) = g.session.receiverChains.map fun rc =>
      lenFld 0x3a#8 (([0x0a#8, 0x21#8, 0x05#8] ++ rc.senderRatchetKey.bytes.toList) ++
        (match rc.chainKey with | none => [] | some ck => [0x1a#8, BitVec.ofNat 8 (34 + u32FldLen ck.index.toNat)] ++ u32Fld 0x08#8 ck.index.toNat ++ ([0x12#8, 0x20#8] ++ keyToBytes32 ck.key)) ++
        (rc.messageKeys.map fun mk => lenFld 0x22#8 (u32Fld 0x08#8 mk.counter.toNat ++ bytesFld 0x2a#8 mk.seed)).flatten) :=
    List.map_congr_left fun rc _ => encReceiverChain_eq rc
  rw [uint32Field_eq 1 _ (by decide), hf2, hf3, hf4, uint32Field_eq 5 _ (by decide), hf6, hf7, bytesField_eq 15 _ (by decide)]
  have hbk13 : bytesField 13 (⟨u8Vec 32 hdr.2.1⟩ : PublicKey).serialize = [0x6a#8, 0x21#8, 0x05#8] ++ ek32 := by
    rw [bytesField_eq 13 _ (by decide), pk_serialize_eq, u8Vec_toList_eq]; simp [ek32, bytesFld, lenFld, hek_len, leb_33]
  have hpend_kyb : ∀ (isB_v pend_v : Bool), g.party = (if isB_v then Party.B else Party.A) →
      msgField 9 (if pend_v then some (encPendingPreKeyX (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr) g.party).pending) else none) ++
      uint32Field 10 (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr) g.party).remoteRegistrationId ++
      uint32Field 11 (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr) g.party).localRegistrationId ++
      bytesField 13 (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr) g.party).aliceBaseKey ++
      msgField 14 (if pend_v then (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr) g.party).kyber.map encPendingKyberX else none) =
      (if pend_v then
         if isB_v then [0x4a#8, 0x23#8, 0x12#8, 0x21#8, 0x05#8] ++ ek32
         else let opkB := match hdr.2.2.2.1.map UInt32.toNat with | none => [] | some u => 0x08#8 :: leb u
              let spkB := i32Fld 0x18#8 hdr.2.2.1.toNat
              [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + spkB.length)] ++ opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ spkB
       else []) ++
      u32Fld 0x50#8 (if isB_v then bobRemoteRegId.toNat else regIdB.toNat) ++
      u32Fld 0x58#8 (if isB_v then regIdB.toNat else regIdA.toNat) ++
      ([0x6a#8, 0x21#8, 0x05#8] ++ ek32) ++
      (if pend_v && !isB_v then lenFld 0x72#8 (u32Fld 0x08#8 hdr.2.2.2.2.1.toNat ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) else []) := by
    intro isB_v pend_v hp_eq; have hmf_none : ∀ t, msgField t none = [] := fun _ => rfl; rw [hp_eq]
    have hbk2 : bytesField 2 (⟨u8Vec 32 hdr.2.1⟩ : PublicKey).serialize = [0x12#8, 0x21#8, 0x05#8] ++ ek32 := by
      rw [bytesField_eq 2 _ (by decide), pk_serialize_eq, u8Vec_toList_eq]; simp [ek32, bytesFld, lenFld, hek_len, leb_33]
    cases isB_v <;> cases pend_v
    all_goals
      simp only [e2eRecordExtras, hdrOfV, Bool.false_eq_true, Bool.true_and, Bool.false_and,
        Bool.not_true, Bool.not_false, ↓reduceIte, Option.map_some, Option.map_none, hmf_none,
        uint32Field_eq 10 _ (by decide), uint32Field_eq 11 _ (by decide), hbk13]
      try simp [List.append_assoc]
    · set opkB := match hdr.2.2.2.1.map UInt32.toNat with | none => ([] : List (BitVec 8)) | some u => 0x08#8 :: leb u
      have hopk : optUint32FieldX 1 (hdr.2.2.2.1.map fun id => id.toBitVec) = opkB := by
        rw [optUint32FieldX_eq 1 _ (by decide)]; cases hopt : hdr.2.2.2.1 <;> simp [opkB, hopt]
      have hopk_len : opkB.length ≤ 6 := by
        cases hopt : hdr.2.2.2.1 with
        | none => simp [opkB, hopt]
        | some id => simp only [opkB, hopt, Option.map_some, List.length_cons]; have hle : (leb id.toNat).length ≤ 5 := lebLen_u32 id.toBitVec.isLt; omega
      have hspk_len : (i32Fld 0x18#8 hdr.2.2.1.toNat).length ≤ 11 := by
        unfold i32Fld; split_ifs; · simp
        · simp only [List.length_cons]; have hle : (leb (sext32 hdr.2.2.1.toNat)).length ≤ 10 := lebLen_u64 (sext32_lt hdr.2.2.1.toBitVec.isLt); omega
      have hpendA : msgField 9 (some (encPendingPreKeyX
          { preKeyId := hdr.2.2.2.1.map fun id => id.toBitVec, signedPreKeyId := hdr.2.2.1.toBitVec
            baseKey := ⟨u8Vec 32 hdr.2.1⟩, timestamp := 0#64 })) =
          [0x4a#8, BitVec.ofNat 8 (35 + opkB.length + (i32Fld 0x18#8 hdr.2.2.1.toNat).length)] ++
            opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ i32Fld 0x18#8 hdr.2.2.1.toNat := by
        rw [msgField_some_eq 9 _ (by decide), encPendingPreKeyX, hopk, hbk2, int32FieldX_eq 3 _ (by decide)]
        have hts : uint64FieldX 4 0#64 = [] := rfl
        rw [hts, List.append_nil, lenFld]
        dsimp only
        have h3 : BitVec.ofNat 8 (3 * 8) = 0x18#8 := by decide
        have h9 : BitVec.ofNat 8 (9 * 8 + 2) = 0x4a#8 := by decide
        rw [h3, h9, show hdr.2.2.1.toBitVec.toNat = hdr.2.2.1.toNat from rfl]
        have hplen : (opkB ++ ([0x12#8, 0x21#8, 0x05#8] ++ ek32) ++ i32Fld 0x18#8 hdr.2.2.1.toNat).length =
            35 + opkB.length + (i32Fld 0x18#8 hdr.2.2.1.toNat).length := by
          simp only [List.length_append, List.length_cons, List.length_nil, hek_len]; omega
        rw [hplen, Nat.mod_eq_of_lt (by omega), leb_lt128 (by omega)]; simp [List.append_assoc]
      have hkybA : msgField 14 (some (encPendingKyberX { preKeyId := hdr.2.2.2.2.1.toBitVec, ciphertext := kyberKey (u8Vec 1568 hdr.2.2.2.2.2) })) =
          lenFld 0x72#8 (u32Fld 0x08#8 hdr.2.2.2.2.1.toNat ++ ([0x12#8, 0xa1#8, 0x0c#8, 0x08#8] ++ kem1568)) := by
        rw [msgField_some_eq 14 _ (by decide)]; congr 1
        simp only [encPendingKyberX, uint32Field_eq 1 _ (by decide), bytesField_eq 2 _ (by decide), kyberKey, u8Vec_toList_eq]
        simp [kem1568, bytesFld, lenFld, hkem_len, leb_1569]
      rw [hpendA, hkybA]; simp [opkB, List.append_assoc]
    · have hpendB : msgField 9 (some (encPendingPreKeyX { preKeyId := none, signedPreKeyId := 0#32, baseKey := ⟨u8Vec 32 hdr.2.1⟩, timestamp := 0#64 })) =
          [0x4a#8, 0x23#8, 0x12#8, 0x21#8, 0x05#8] ++ ek32 := by
        have h1 : optUint32FieldX 1 none = [] := rfl
        have h3 : int32FieldX 3 0#32 = [] := rfl
        have h4 : uint64FieldX 4 0#64 = [] := rfl
        rw [msgField_some_eq 9 _ (by decide), encPendingPreKeyX]
        dsimp only; rw [h1, h3, h4, hbk2, List.nil_append, List.append_nil, List.append_nil, lenFld]
        have hlen35 : ([0x12#8, 0x21#8, 0x05#8] ++ ek32).length = 35 := by simp [hek_len]
        rw [hlen35, Nat.mod_eq_of_lt (by decide), leb_35]; rfl
      rw [hpendB]; simp
  have hpk := hpend_kyb (partyToBool g.party) g.session.pendingPreKey (by cases g.party <;> rfl)
  have hpk' := congrArg (· ++ bytesFld 0x7a#8 g.session.pqRatchetState) hpk
  simp only [List.append_assoc] at hpk' ⊢
  rw [show BitVec.ofNat 8 (1 * 8) = 0x08#8 by decide, show BitVec.ofNat 8 (5 * 8) = 0x28#8 by decide,
    show BitVec.ofNat 8 (15 * 8 + 2) = 0x7a#8 by decide, hpk']
  cases g.session.senderChain <;> simp [encSenderChain_msg_eq, ek32, kem1568, List.append_assoc]

theorem encode_e2eEncodeSessionRecord_eq {ℓ : Nat} {Pt : Type}
    (regIdA regIdB bobRemoteRegId : BitVec 32)
    (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (g : GhostState Bytes) :
    BitCodec.encode (e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)) =
      ((partyToBool g.party ::
          fl ((encodeRecordUnderExtras
            (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g).take recCapBytes)) ++
        [false]) ++
      BitCodec.encode g.epoch ++
      ((((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs).flatMap
          fun p => true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)) ++
        [false]) := by
  have hp_enc : BitCodec.encode g.party = [partyToBool g.party] := by cases g.party <;> rfl
  have hcap : 32 * 24000 = recCapBytes := rfl
  simp only [e2eEncodeSessionRecord, binStateOfUnderExtras, EpochGhost.ofGhost, hcap]
  change BitCodec.encode g.party ++
    (BitCodec.encode ((encodeRecordUnderExtras
      (e2eRecordExtras regIdA regIdB bobRemoteRegId (hdrOfV hdr)) g).take recCapBytes) ++
      (BitCodec.encode g.epoch ++
        BitCodec.encode ((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs))) = _
  rw [hp_enc, encode_eq_fl, encodeList_eq_flatMap]
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rfl

end WireDecomp

end Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordEmit
