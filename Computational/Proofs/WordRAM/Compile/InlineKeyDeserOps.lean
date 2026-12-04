/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline key-deserialization entry (`pkDeserialize`, lane L1e)

Untrusted. Inline (macro-free) entry for `pkDeserialize` (`B 33 → .opt PK`, `cost = 33`), at `16 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps)
open _root_.CryptoGames.LibsignalSession (PublicKey djbType)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac
  det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb rdVal
  rdVal_lt rdVal_sb memW memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode rd_det wr_det Keep det_paramG fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  encode_bv_length closeCode wordsFor_le_self div_lt_wordsFor mask_eq)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (bits_le_ten)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length dfixCode
  dstepCode dbodyCode deconvLoop dfix_det dstep_det dbodyG and_one_of_testBit encode_bytes_dB)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (dB_cons flatMap_encode_deframe)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (det_straight_both singleTbl_OK
  singleTbl_bnd)

/-! ## 1. Arithmetic & `PublicKey.deserialize` characterization -/

private theorem nat_xor_eq_zero_iff (a b : Nat) : (a ^^^ b) = 0 ↔ a = b :=
  ⟨fun h => Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (fun n => n.testBit i) h
      rw [Nat.testBit_xor, Nat.zero_testBit] at hi; revert hi
      cases a.testBit i <;> cases b.testBit i <;> decide,
   fun h => h ▸ Nat.xor_self a⟩

private theorem and_511_lt (a : Nat) : a &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
private theorem xor_11_lt (a : Nat) : (a &&& 511) ^^^ 11 < 512 := Nat.xor_lt_two_pow (n := 9) (and_511_lt a) (by norm_num)

private theorem word0_and_511 {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (t : BitVec 8) (rest : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode (t :: rest)).length = BitCodec.encode (t :: rest)) :
    m0 a &&& 511 = 1 + 2 * t.toNat := by
  have hlen : 9 ≤ (BitCodec.encode (t :: rest)).length := by
    change 9 ≤ (true :: (BitCodec.encode t ++ BitCodec.encode rest)).length
    rw [List.length_cons, List.length_append, encode_bv_length]; omega
  have hsb := (unpackWords_eq_iff_sb (by omega) m0 a (BitCodec.encode (t :: rest))).mp hunp
  apply Nat.eq_of_testBit_eq; intro i
  rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi9 : i < 9
  · simp only [hi9, decide_true, Bool.and_true]
    have hbit := hsb i (by omega)
    unfold sb at hbit
    rw [Nat.div_eq_of_lt (by omega : i < w), Nat.mod_eq_of_lt (by omega : i < w), Nat.add_zero] at hbit
    rw [hbit]
    cases i with
    | zero => simp only [Nat.testBit_zero]; change true = decide ((1 + 2 * t.toNat) % 2 = 1); symm; simp
    | succ k =>
      rw [Nat.testBit_succ, show (1 + 2 * t.toNat) / 2 = t.toNat by omega]
      change (BitCodec.encode t ++ BitCodec.encode rest)[k]'(by rw [List.length_append, encode_bv_length]; omega) = _
      rw [List.getElem_append_left (by rw [encode_bv_length]; omega)]
      change (List.ofFn fun (j : Fin 8) => t.getLsbD j.val)[k]'(by simpa using (show k < 8 by omega)) = _
      rw [List.getElem_ofFn]; rfl
  · simp only [hi9, decide_false, Bool.and_false]
    symm; apply Nat.testBit_lt_two_pow
    have := t.isLt; have : 2 ^ 9 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega); omega

theorem deser_flag_zero_iff {w : Nat} (hw : 16 ≤ w) (m0 : Nat → Nat) (a : Nat)
    (bs : List (BitVec 8))
    (hunp : unpackWords w m0 a (BitCodec.encode bs).length = BitCodec.encode bs) :
    (298 - (BitCodec.encode bs).length) + ((m0 a &&& 511) ^^^ 11) = 0 ↔
      ∃ rest, bs = djbType :: rest ∧ 32 ≤ rest.length := by
  have hlen : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
  constructor
  · intro hz
    have h2' : m0 a &&& 511 = 11 := (nat_xor_eq_zero_iff _ _).mp (by omega)
    have hge : 33 ≤ bs.length := by omega
    cases bs with
    | nil => simp at hge
    | cons t rest =>
      have hw0 := word0_and_511 hw m0 a t rest hunp; rw [hw0] at h2'
      exact ⟨rest, congrArg (· :: rest) (BitVec.eq_of_toNat_eq (by change t.toNat = 5; omega)), by simp at hge; omega⟩
  · rintro ⟨rest, rfl, hrest⟩
    have hw0 := word0_and_511 hw m0 a djbType rest hunp
    have hdjb : djbType.toNat = 5 := rfl
    rw [hw0, hdjb, show (1 + 2 * 5) ^^^ 11 = 0 by decide]
    simp at hlen; omega

private theorem pkDeserialize_toOption_of_valid (rest : List (BitVec 8)) (h : 32 ≤ rest.length) :
    (PublicKey.deserialize (djbType :: rest)).toOption =
      some ⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h]⟩⟩ := by
  simp [PublicKey.deserialize, h, Except.toOption]

private theorem pkDeserialize_toOption_of_invalid (bs : List (BitVec 8))
    (h : ¬ ∃ rest, bs = djbType :: rest ∧ 32 ≤ rest.length) :
    (PublicKey.deserialize bs).toOption = none := by
  cases bs with
  | nil => rfl
  | cons t rest =>
    simp only [PublicKey.deserialize]
    by_cases ht : t = djbType
    · subst ht; simp [show ¬ 32 ≤ rest.length from fun hge => h ⟨rest, rfl, hge⟩, Except.toOption]
    · simp [ht, Except.toOption]

theorem encode_pk_of_take32 (rest : List (BitVec 8)) (h : 32 ≤ rest.length) :
    BitCodec.encode (⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left h]⟩⟩ : PublicKey) =
      deframe 32 rest := by
  change (rest.take 32).flatMap BitCodec.encode = deframe 32 rest
  rw [flatMap_encode_deframe, List.length_take, Nat.min_eq_left h]
  unfold deframe; congr 1; funext t; unfold dB
  simp [List.getD_eq_getElem?_getD, show t.val / 8 < 32 by omega]

/-! ## 2. Code & deterministic blocks -/

@[expose] def pkDeserExtra : Nat := 1450

@[expose] def deserCheckCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .load u2 xA, .bin .add xA xA xB, .load u4 xA, .const xB 511, .bin .and u4 u4 xB,
   .const u5 11, .bin .xor u4 u4 u5, .const u3 298, .bin .sub u3 u3 u2, .bin .add u3 u3 u4, .const u4 0]

@[expose] def deserValidSetup (w : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .copy xF regHp, .bin .add u3 xF u5, .store xF u3, .const xE 256, .store u3 xE,
   .bin .add xD u3 u5, .store xD u4, .const u2 (wordsFor w 256 + 2), .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask u5 u2, .bin .sub xMask xMask u5,
   .bin .add xMask xMask xMask, .bin .add xMask xMask u5, .const xS 9, .const xP 0]

@[expose] def deserValidArm (w dst oF : Nat) : List (RAMInstr numRegs) :=
  deserValidSetup w ++ (deconvLoop (oF + 37) ++ closeCode dst)

@[expose] def pkDeserFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  deserCheckCode dst ++
    (.branch (.eq u3 u4) (oF + 19) :: .store u1 u4 :: .jump (oF + 84) :: deserValidArm w dst oF)

@[simp] private theorem pkDeserFin_length (w dst oF : Nat) : (pkDeserFin w dst oF).length = 84 := rfl

@[expose] def deserM1 (m0 : Nat → Nat) (hp : Nat) : Nat → Nat :=
  Function.update (Function.update (Function.update m0 hp (hp + 1)) (hp + 1) 256) (hp + 2) 0

@[expose] def deserRs (w fp hp x : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp + (wordsFor w 256 + 2) else if i = regFp then fp
  else if i = xW then w else if i = xMask then 2 ^ w - 1 else if i = xD then hp + 2
  else if i = xA then x + 1 else if i = xE then 256 else if i = xB then 511
  else if i = xF then hp else 0

@[expose] def PkDeserInv (w a d : Nat) (rest : List (BitVec 8)) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ 32 ∧ c.queries = q0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
  c.data.regs xD = d ∧ c.data.regs xE = 256 ∧ c.data.regs xB = 511 ∧
  c.data.regs xS = 9 + 9 * (32 - k) ∧ c.data.regs xP = 8 * (32 - k) ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i) ∧
  (∀ y, y < d → c.data.mem y = m0 y) ∧
  (∀ t, t < 8 * (32 - k) → sb w c.data.mem d t = dB rest t) ∧
  c.data.mem (d + 8 * (32 - k) / w) < 2 ^ (8 * (32 - k) % w)

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem pkDeser_dbody_det (oB : Nat) (hb : BlockAt p oB dbodyCode) (a d : Nat)
    (rest : List (BitVec 8)) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 k : Nat) (hw : 16 ≤ w)
    (hfa : Fits w (a + 297 / w + 1)) (hfd : Fits w (d + 256 / w + 1))
    (hsrc : ∀ t, t < 298 → a + t / w < d)
    (hfr : ∀ j, j < 32 → sb w m0 a (9 + 9 * j) = true)
    (hdat : ∀ j t, j < 32 → t < 8 → sb w m0 a (9 + 9 * j + 1 + t) = dB rest (8 * j + t)) :
    DetB (spec := spec) w M p oB 42 (PkDeserInv w a d rest m0 rs q0 (k + 1)) dbodyG
      (fun _ c' => PkDeserInv w a d rest m0 rs q0 k c') 42 := by
  have hw0 : 0 < w := by omega
  have hfS0 : Fits w 297 := fits_two_pow_le hw (by norm_num)
  have hfP0 : Fits w 256 := fits_two_pow_le hw (by norm_num)
  refine det_paramG _ (fun c => c.data.mem) (fun m c => PkDeserInv w a d rest m0 rs q0 (k + 1) c ∧
    c.data.mem = m) _ _ (fun c hc => ⟨hc, rfl⟩) fun m => ?_
  by_cases hk : k + 1 ≤ 32
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 42 42 dbodyG
      (fun _ _ => True)).mono' (fun _ hc => hk hc.1.1) (fun _ _ hc _ => (hk hc.1.1).elim) le_rfl
  let j := 32 - (k + 1); have hj1 : 32 - k = j + 1 := by omega
  let S := 9 + 9 * j; let P := 8 * j
  let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hfa' : Fits w (a + S / w + 1) := fits_mono hfa (by have := Nat.div_le_div_right (c := w) (show S ≤ 297 by omega); omega)
  have hfd' : Fits w (d + P / w + 1) := fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show P ≤ 256 by omega); omega)
  have hg9 : g < 2 ^ 9 := rdVal_lt _ _ _ 9 (by omega)
  let g' := (g >>> 1) * (g &&& 1)
  have hg' : g' < 2 ^ 8 := by
    have hf : g &&& 1 ≤ 1 := Nat.and_le_right
    have hsh : g >>> 1 < 2 ^ 8 := by rw [Nat.shiftRight_eq_div_pow]; omega
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hf) (Nat.mul_one _).le) hsh
  have hR := (rd_det (spec := spec) (M := M) oB hb.left.left.left a S hw hfa' (fits_mono hfS0 (by omega))).mono'
    (Pre' := fun c => PkDeserInv w a d rest m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9) ∧
      PkDeserInv w a d rest m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (fun _ ⟨⟨_, _, hW', hM', hA', _, _, hB', hS', _⟩, _⟩ => ⟨hW', hM', hA', hS', hB'⟩)
    (fun _ _ hc hq => ⟨hq, hc⟩) le_rfl
  have hF := dfix_det (spec := spec) (M := M) (p := p) (oB + 19) (by simpa using hb.left.left.right) g S hw hg9 (fits_mono hfS0 (by omega))
  have hRF := det_seq hR hF fun _ _ _ ⟨⟨_, _, hkeep, hu3⟩, ⟨_, _, _, _, _, _, _, _, hS', _⟩, hm⟩ =>
    ⟨by rw [hu3, hm], by rw [hkeep xS (by decide), hS']⟩
  have hW := wr_det (spec := spec) (M := M) (oB + 19 + 7) (by simpa using hb.left.right) d P g' hw (lt_trans hg' (by norm_num)) hfd' (fits_mono hfP0 (by omega))
  have hRFW := det_seq hRF hW fun _ _ _ ⟨⟨⟨_, hm1, hk1, _⟩, ⟨_, _, hW', _, _, hD', _, _, _, hP', _, _, _, hinv⟩, _⟩, ⟨_, hm2, _, hu3, hk2⟩⟩ =>
    ⟨by rw [hk2 xW (by decide) (by decide), hk1 xW (by decide)]; exact hW',
     by rw [hk2 xD (by decide) (by decide), hk1 xD (by decide)]; exact hD',
     by rw [hk2 xP (by decide) (by decide), hk1 xP (by decide), hP'], hu3, by rw [hm2, hm1]; exact hinv⟩
  have hS := dstep_det (spec := spec) (M := M) (oB + 19 + 7 + 14) (by simpa [dbodyCode] using hb.right) P hw (fits_mono hfP0 (by omega))
  have hAll := det_seq hRFW hS fun _ _ _ ⟨⟨⟨⟨_, _, hk1, _⟩, ⟨_, _, _, _, _, _, _, _, _, hP', _⟩, _⟩, ⟨_, _, _, _, hk2⟩⟩, ⟨_, _, hk3⟩⟩ => by
    rw [hk3 xP (by decide), hk2 xP (by decide) (by decide), hk1 xP (by decide), hP']
  refine hAll.mono' (fun _ h => h) (fun c _ _ ⟨⟨⟨⟨⟨hq1, hm1, hk1, _⟩, hI, hm⟩, ⟨hq2, hm2, hS2, _, hk2⟩⟩, ⟨hq3, hm3, hk3⟩⟩, ⟨hq4, hm4, hP4, hk4⟩⟩ _ => ?_) le_rfl
  obtain ⟨_, hq0, hW', hM', hA', hD', hE', hB', _, _, hrs, hlow, hcopy, hinv⟩ := hI
  set c3 := execs wrCode (execs dfixCode (execs rdCode c))
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → (execs dstepCode c3).data.regs i = c.data.regs i :=
    fun i hi h1 h2 => by show (execs dstepCode c3).data.regs i = _; rw [hk4 i hi h1, hk3 i hi, hk2 i hi h2, hk1 i hi]
  have hmemB : (execs dstepCode c3).data.mem = memW w m d P g' := by
    show (execs dstepCode c3).data.mem = _; rw [hm4, hm3, hm2, hm1, hm]
  have hlow' : ∀ y, y < d → m y = m0 y := fun y hy => by rw [← hm]; exact hlow y hy
  have hinv' : m (d + P / w) < 2 ^ (P % w) := by rw [← hm]; exact hinv
  have hbit : ∀ t, t < 9 → g.testBit t = sb w m0 a (S + t) := fun t ht => by
    show (rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9).testBit t = _
    rw [rdVal_sb hw0 m a S 9 t (by omega) ht]; unfold sb; rw [hlow' _ (hsrc _ (by omega))]
  have hfix : g &&& 1 = 1 := by
    rw [and_one_of_testBit]; have h0 := hbit 0 (by omega)
    rw [show S + 0 = 9 + 9 * j by omega, hfr j (by omega)] at h0; simp [h0]
  refine ⟨by omega, by show (execs dstepCode c3).queries = _; rw [hq4, hq3, hq2, hq1, hq0],
    by rw [hregs xW (by decide) (by decide) (by decide)]; exact hW',
    by rw [hregs xMask (by decide) (by decide) (by decide)]; exact hM',
    by rw [hregs xA (by decide) (by decide) (by decide)]; exact hA',
    by rw [hregs xD (by decide) (by decide) (by decide)]; exact hD',
    by rw [hregs xE (by decide) (by decide) (by decide)]; exact hE',
    by rw [hregs xB (by decide) (by decide) (by decide)]; exact hB',
    by show (execs dstepCode c3).data.regs xS = _; rw [hk4 xS (by decide) (by decide), hk3 xS (by decide), hS2, hfix, hj1]; omega,
    by show (execs dstepCode c3).data.regs xP = _; rw [hP4, show 8 * (32 - k) = P + 8 by omega],
    fun i hi h1 h2 => by rw [hregs i hi h2 h1]; exact hrs i hi h1 h2,
    fun y hy => by
      rw [hmemB, memW_other (w := w) m d P g' y (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _)))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
      exact hlow' y hy,
    fun t ht => by
      rw [hj1] at ht; rw [hmemB]
      by_cases htt : t < P
      · rw [sb_memW_lt hw0 _ _ _ _ _ htt, ← hm]; exact hcopy t (by omega)
      · obtain ⟨t', rfl⟩ : ∃ t', t = P + t' := ⟨t - P, by omega⟩
        rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv']
        show ((g >>> 1) * (g &&& 1)).testBit t' = _
        rw [hfix, Nat.mul_one, Nat.testBit_shiftRight, hbit (1 + t') (by omega),
          show S + (1 + t') = 9 + 9 * j + 1 + t' by omega, hdat j t' (by omega) (by omega)],
    by rw [hmemB, show 8 * (32 - k) = P + 8 by omega]; exact memW_inv hw0 m d P g' 8 (by omega) hg' hinv'⟩

private theorem pkDeser_loop_det (oL : Nat) (hb : BlockAt p oL (deconvLoop oL)) (a d : Nat)
    (rest : List (BitVec 8)) (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfa : Fits w (a + 297 / w + 1)) (hfd : Fits w (d + 256 / w + 1))
    (hsrc : ∀ t, t < 298 → a + t / w < d)
    (hfr : ∀ j, j < 32 → sb w m0 a (9 + 9 * j) = true)
    (hdat : ∀ j t, j < 32 → t < 8 → sb w m0 a (9 + 9 * j + 1 + t) = dB rest (8 * j + t)) :
    ∃ g, DetB (spec := spec) w M p oL 44 (PkDeserInv w a d rest m0 rs q0 32) g
      (fun _ c' => PkDeserInv w a d rest m0 rs q0 0 c') (32 * 44 + 1) := by
  have hbr : p[oL]? = some (.branch (.eq xP xE) (oL + 42 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := dbodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 42]? = some (.jump oL) := by
    have := hb.get (i := 1 + dbodyCode.length) (by simp [deconvLoop, dbodyCode, rdCode, dfixCode, wrCode, dstepCode])
    rw [← Nat.add_assoc] at this; simpa [deconvLoop, dbodyCode, rdCode, dfixCode, wrCode, dstepCode] using this
  have hbody : BlockAt p (oL + 1) dbodyCode :=
    (show BlockAt p oL ([RAMInstr.branch (.eq xP xE) (oL + 44)] ++ (dbodyCode ++ [.jump oL])) from
      by simpa [deconvLoop] using hb).right.left
  exact ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
    (PkDeserInv w a d rest m0 rs q0) (gB := dbodyG) hbr hj
    (fun _ _ _ hI => by simpa [PkDeserInv, goto] using hI)
    (fun _ _ hI => by simp [condHolds, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1])
    (fun _ _ _ hI => by have := hI.1; simp [condHolds, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1]; omega)
    (fun k => pkDeser_dbody_det (oL + 1) hbody a d rest m0 rs q0 k hw hfa hfd hsrc hfr hdat) 32⟩

@[expose] def CheckPost (fp hp dst x : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
  c.data.regs u1 = fp + dst ∧ c.data.regs xA = x + 1 ∧ c.data.regs xB = 511 ∧
  c.data.regs u4 = 0 ∧ c.data.regs u3 = (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11)

set_option linter.unusedSimpArgs false in
theorem deserCheck_det (dst oF : Nat) (hb : BlockAt p oF (deserCheckCode dst))
    (q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + pkDeserExtra))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 2 ≤ hp) :
    DetB (spec := spec) w M p oF 16
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (deserCheckCode dst)) (fun _ c' => CheckPost fp hp dst x m0 q0 c') 16 := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hand := and_511_lt (m0 (x + 1)); have hxor := xor_11_lt (m0 (x + 1))
  unfold pkDeserExtra at hfit
  exact det_straight_both (deserCheckCode dst) oF hb fun c ⟨hq, hfp, hhp, hm, hx0⟩ => by
    exec_simp [deserCheckCode, CheckPost, hq, hfp, hhp, hm, hfd1, hx0]; det_fits

set_option linter.unusedSimpArgs false in
theorem deserSetup_det (rest : List (BitVec 8)) (oS : Nat) (hb : BlockAt p oS (deserValidSetup w))
    (q0 fp hp dst x : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + pkDeserExtra)) :
    DetB (spec := spec) w M p oS 18 (CheckPost fp hp dst x m0 q0) (execs (deserValidSetup w))
      (fun _ c' => PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0 32 c') 18 := by
  have hwf : Fits w w := Nat.lt_two_pow_self
  have hWl := wordsFor_le_self (w := w) (L := 256) (by omega)
  have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmask := mask_eq (w := w) (by omega)
  unfold pkDeserExtra at hfit
  exact det_straight_both (deserValidSetup w) oS hb fun c ⟨hq, hfp, hhp, hm, _, hxA, hxB, hu4, _⟩ => by
    refine ⟨?_, ?_⟩
    · exec_simp [deserValidSetup, hhp, hu4]
      exact ⟨fits_two_pow_le hw (by norm_num), fits_mono hfit (by omega), fits_two_pow_le hw (by norm_num),
        fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega), hwf,
        fits_mono hwf (by omega), by rw [hsh]; exact hpw, by rw [hsh]; unfold Fits; omega,
        by rw [hsh]; unfold Fits; omega, by rw [hmask]; unfold Fits; omega,
        fits_two_pow_le hw (by norm_num), fits_two_pow_le hw (by norm_num)⟩
    · exec_simp [PkDeserInv, deserValidSetup, hq, hfp, hhp, hm, hxA, hxB, hu4,
        Nat.sub_self, Nat.mul_zero, Nat.add_zero, hmask, le_refl]
      refine ⟨?_, fun y _ => by simp [deserM1, show hp + 1 + 1 = hp + 2 by omega, Function.update_apply],
        fun t ht => absurd ht (Nat.not_lt_zero _), by simp⟩
      rintro ⟨k, hk⟩ hi h1 h2; simp only at hi
      interval_cases k <;> simp_all [deserRs, regHp, regFp, Fin.ext_iff]

private def PkDeserPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + pkDeserExtra ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.opt (.base .pk))
    (PublicKey.deserialize bs).toOption (c'.data.mem (fp + dst))

set_option linter.unusedSimpArgs false in
private theorem deserClose_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (rest : List (BitVec 8))
    (hrest : 32 ≤ rest.length) (dst oC : Nat) (hb : BlockAt p oC (closeCode dst))
    (hbase q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hfit : Fits w (hp + pkDeserExtra)) (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp) :
    DetB (spec := spec) w M p oC 3
      (PkDeserInv w (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0 0)
      (execs (closeCode dst))
      (fun _ c' => PkDeserPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst (djbType :: rest) m0 q0 c') 3 := by
  have hw0 : 0 < w := by omega
  have hWl := wordsFor_le_self (w := w) (L := 256) hw0
  have hfit' := hfit; unfold pkDeserExtra at hfit'
  exact det_straight_both (closeCode dst) oC hb fun c ⟨_, hq, _, _, _, _, _, _, _, _, hregs, hlow, hsb, _⟩ => by
    have hfp : c.data.regs regFp = fp := by rw [hregs regFp (by decide) (by decide) (by decide)]; simp [deserRs, regFp, regHp]
    have hhp : c.data.regs regHp = hp + (wordsFor w 256 + 2) := by rw [hregs regHp (by decide) (by decide) (by decide)]; simp [deserRs, regFp, regHp]
    have hxF : c.data.regs xF = hp := by rw [hregs xF (by decide) (by decide) (by decide)]; simp [deserRs, regFp, regHp]
    refine ⟨by exec_simp [closeCode, hfp]; det_fits, ?_⟩
    have hm' : (execs (closeCode dst) c).data.mem = Function.update c.data.mem (fp + dst) hp := by exec_simp [closeCode, hfp, hxF]
    have hhp' : (execs (closeCode dst) c).data.regs regHp = hp + (wordsFor w 256 + 2) := by
      simp only [regHp] at hhp ⊢; exec_simp [closeCode, hhp]
    have hfp' : (execs (closeCode dst) c).data.regs regFp = fp := by
      simp only [regFp] at hfp ⊢; exec_simp [closeCode, hfp]
    refine ⟨by rw [execs_queries, hq], hfp', by rw [hhp']; omega, by rw [hhp']; unfold pkDeserExtra; omega,
      fun a ha hne => by
        rw [hm', Function.update_of_ne hne, hlow a (by omega)]
        simp [deserM1, Function.update_apply, show a ≠ hp + 2 by omega, show a ≠ hp + 1 by omega, show a ≠ hp by omega],
      ?_⟩
    rw [pkDeserialize_toOption_of_valid rest hrest]
    have hm_hp : Function.update c.data.mem (fp + dst) hp hp = hp + 1 := by
      rw [Function.update_of_ne (by omega), hlow hp (by omega)]; simp [deserM1, Function.update_apply]
    simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
    rw [hhp', hm', Function.update_self, hm_hp]
    have henc : @sEnc (atomicSig ℓ Pt) _ .pk ⟨⟨rest.take 32, by simp [List.length_take, Nat.min_eq_left hrest]⟩⟩ = deframe 32 rest :=
      encode_pk_of_take32 rest hrest
    refine ⟨by omega, hbh, by omega, by omega, by rw [henc, deframe_length]; exact fits_two_pow_le hw (by norm_num), ?_⟩
    rw [henc]
    refine ⟨by rw [Function.update_of_ne (by omega), hlow (hp + 1) (by omega), deframe_length]; simp [deserM1, Function.update_apply],
      by omega, by rw [deframe_length]; show (hp + 1) + 1 + wordsFor w 256 ≤ _; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [deframe_length] at hi
    have hsbm : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1 + 1) i = sb w c.data.mem (hp + 2) i := by
      unfold sb; rw [show hp + 1 + 1 + i / w = hp + 2 + i / w by omega,
        Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 2 by omega) (Nat.le_add_right _ _)))]
    rw [hsbm, hsb i (by omega)]; simp only [deframe, List.getElem_ofFn]

set_option linter.unusedSimpArgs false in
private theorem deserInvalid_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hinv : ¬ ∃ rest, bs = djbType :: rest ∧ 32 ≤ rest.length) (oE : Nat)
    (hb : BlockAt p oE [.store u1 u4]) (hbase q0 fp hp dst x : Nat) (m0 : Nat → Nat) :
    DetB (spec := spec) w M p oE 1 (CheckPost fp hp dst x m0 q0) (execs [.store u1 u4])
      (fun _ c' => PkDeserPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') 1 :=
  det_straight_both [.store u1 u4] oE hb fun c ⟨hq, hfp, hhp, hm, hu1, _, _, hu4, _⟩ => by
    exec_simp [PkDeserPost, hq, hfp, hhp, hm, hu1, hu4, le_refl]
    refine ⟨by omega, fun _ _ hne => by simp [hne], ?_⟩
    rw [pkDeserialize_toOption_of_invalid bs hinv]; rfl

private theorem pkDeserFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (pkDeserFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 84
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + pkDeserExtra)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => PkDeserPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') pkDeserExtra := by
  have h' : BlockAt p oF (deserCheckCode dst ++ ([RAMInstr.branch (.eq u3 u4) (oF + 19)] ++
      ([RAMInstr.store u1 u4] ++ ([RAMInstr.jump (oF + 84)] ++ deserValidArm w dst oF)))) := hblk
  have hBr : p[oF + 16]? = some (.branch (.eq u3 u4) (oF + 16 + 1 + 2)) := h'.right.left.singleton
  have hJmp : p[oF + 16 + 1 + 1]? = some (.jump (oF + 16 + (1 + 2 + 65))) := h'.right.right.right.left.singleton
  have hArm : BlockAt p (oF + 19) (deserValidSetup w ++ (deconvLoop (oF + 37) ++ closeCode dst)) := h'.right.right.right.right
  have hw0 : 0 < w := by omega
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
      c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x ∧
      (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + pkDeserExtra)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs))
    _ (fun _ ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + pkDeserExtra)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs)
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hmx, hbx, hxp, hunp⟩ := hValid
    have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
    have hw1 : 1 ≤ wordsFor w (BitCodec.encode bs).length := by
      unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
    have hChkDet := deserCheck_det (spec := spec) (M := M) dst oF h'.left q0 fp hp x m0 hw hfit (by omega) (by omega)
    by_cases hOk : ∃ rest, bs = djbType :: rest ∧ 32 ≤ rest.length
    · obtain ⟨rest, rfl, hrest⟩ := hOk
      have hflag0 : (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11) = 0 := by
        rw [hmx]; exact (deser_flag_zero_iff hw m0 (x + 1) (djbType :: rest) hunp).mpr ⟨rest, rfl, hrest⟩
      have hfit' := hfit; unfold pkDeserExtra at hfit'
      have hl' : 298 ≤ (BitCodec.encode (djbType :: rest)).length := by simp at hl; omega
      have hsrcW : ∀ t, t < 298 → x + 1 + t / w < hp := fun t ht => by have := div_lt_wordsFor hw0 (lt_of_lt_of_le ht hl'); omega
      have hbits : ∀ t (ht : t < 298), sb w (deserM1 m0 hp) (x + 1) t =
          (frameF (djbType :: rest).length (dB (djbType :: rest)))[t]'(by rw [frameF_length]; simp; omega) := fun t ht => by
        have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) (BitCodec.encode (djbType :: rest))).mp hunp t (lt_of_lt_of_le ht hl')
        have e : (BitCodec.encode (djbType :: rest))[t]'(lt_of_lt_of_le ht hl') =
            (frameF (djbType :: rest).length (dB (djbType :: rest)))[t]'(by rw [frameF_length]; simp; omega) := by simp only [encode_bytes_dB]
        rw [← e, ← hsrc]; unfold sb; have := hsrcW t ht
        simp [deserM1, show x + 1 + t / w ≠ hp + 2 by omega, show x + 1 + t / w ≠ hp + 1 by omega, show x + 1 + t / w ≠ hp by omega]
      have hSetDet := deserSetup_det (spec := spec) (M := M) rest (oF + 19) hArm.left q0 fp hp dst x m0 hw hfit
      obtain ⟨gL, hLoopDet⟩ := pkDeser_loop_det (spec := spec) (w := w) (M := M) (p := p) (oF + 37)
        hArm.right.left (x + 1) (hp + 2) rest (deserM1 m0 hp) (deserRs w fp hp x) q0 hw
        (fits_mono hfit' (by have := div_lt_wordsFor hw0 (lt_of_lt_of_le (show 297 < 298 by norm_num) hl'); omega))
        (fits_mono hfit' (by have := Nat.div_le_self 256 w; omega))
        (fun t ht => by have := hsrcW t ht; omega)
        (fun j hj => by
          rw [hbits _ (by omega), frameF_getElem]
          have : 33 ≤ (djbType :: rest).length := by simp; omega
          simp only [show 9 + 9 * j ≠ 9 * (djbType :: rest).length by omega, ite_false, show (9 + 9 * j) % 9 = 0 by omega, ite_true])
        (fun j t hj ht => by
          rw [hbits _ (by omega), frameF_getElem]
          have : 33 ≤ (djbType :: rest).length := by simp; omega
          simp only [show 9 + 9 * j + 1 + t ≠ 9 * (djbType :: rest).length by omega, ite_false,
            show (9 + 9 * j + 1 + t) % 9 = t + 1 by omega, show (9 + 9 * j + 1 + t) / 9 = j + 1 by omega, show t + 1 ≠ 0 by omega]
          rw [show 8 * (j + 1) + (t + 1) - 1 = 8 * j + t + 8 by omega, dB_cons]; simp [show ¬ (8 * j + t + 8 < 8) by omega])
      have hClsDet := deserClose_det (spec := spec) (M := M) ℓ Pt rest hrest dst (oF + 37 + 44) hArm.right.right
        hbase q0 fp hp x m0 hw hfit (by omega) hbh
      have hA2 := det_seq (det_seq hSetDet hLoopDet fun _ _ _ hq => hq) hClsDet fun _ _ _ hq => hq.2
      have hIte := det_ite_true (spec := spec) (w := w) (M := M) (p := p) (o := oF + 16) (le := 1) (lt := 65)
        (.eq u3 u4) (Pre := CheckPost fp hp dst x m0 q0) hBr hJmp hA2
        (fun _ _ hc => by simp [condHolds, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2, hflag0])
        (fun _ _ hc => by simpa [CheckPost, goto] using hc)
      exact ⟨_, (det_seq hChkDet hIte fun _ _ _ hq => hq).mono'
        (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq.2.2)
        (by simp only [pkDeserExtra]; omega)⟩
    · have hflag_nz : (298 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 11) ≠ 0 :=
        fun hz => hOk ((deser_flag_zero_iff hw m0 (x + 1) bs hunp).mp (hmx ▸ hz))
      have hInvDet := deserInvalid_det (spec := spec) (w := w) (M := M) ℓ Pt bs hOk (oF + 16 + 1) h'.right.right.left hbase q0 fp hp dst x m0
      have hIte := det_ite_false (spec := spec) (w := w) (M := M) (p := p) (o := oF + 16) (le := 1) (lt := 65)
        (.eq u3 u4) (Pre := CheckPost fp hp dst x m0 q0) hBr hJmp hInvDet
        (fun _ _ hc => by simp only [condHolds, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2, decide_eq_false_iff_not]; exact hflag_nz)
        (fun _ _ hc => by simpa [CheckPost, goto] using hc)
      exact ⟨_, (det_seq hChkDet hIte fun _ _ _ hq => hq).mono'
        (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; simpa [PkDeserPost, goto] using hq.2)
        (by simp only [pkDeserExtra]; omega)⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 84 _ id
      (fun _ _ => False)).mono' (fun _ ⟨_, _, _, _, _, hP, hB⟩ => hValid ⟨hP, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

end Det

/-! ## 3. Wide-field accounting, `GenOK`, and table -/

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

private theorem wideSum_pkDeserFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w)
    (hd : dst ≤ N) (ho : oF + 84 ≤ N) : wideSum N (pkDeserFin w dst oF) ≤ 88 := by
  have hWl := wordsFor_le_self (w := w) (L := 256) hw
  have := bits_le_ten (v := wordsFor w 256 + 2) (by omega)
  widesum_auto

@[expose] def codePkDeser (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => pkDeserFin w dst oF)

private theorem gen_pkDeser {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 16 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.pkDeserialize))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codePkDeser w ga la) (la + 84) (opReq ra)
      (fun ρ => Xa ρ + pkDeserExtra)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.pkDeserialize a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codePkDeser, codeUn, List.length_append, hlA, pkDeserFin_length],
    fun ρ => tA ρ + pkDeserExtra, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codePkDeser, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.pkDeserialize a) a
    offs dst room oP la 84 tA (fun _ => pkDeserExtra) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := pkDeserFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (hlA offs (dst + 1) oP ▸ hblk.right)
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def pkDeserializeOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .pkDeserialize where
  code := codePkDeser w; len := (· + 84); req := opReq; x _ := pkDeserExtra

@[expose] def atomicKeyDeserTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pkDeserialize => some (pkDeserializeOp ℓ Pt w)
  | _ => none

omit [BitCodec Pt] in
private theorem atomicKeyDeserTbl_supp (w : Nat) :
    ∀ o io, atomicKeyDeserTbl ℓ Pt w o = some io → ∃ h : o = .pkDeserialize, h ▸ io = pkDeserializeOp ℓ Pt w := by
  intro o io h; cases o <;> simp only [atomicKeyDeserTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicKeyDeserTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicKeyDeserTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicKeyDeserTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_pkDeser ℓ Pt hw a ga la ra Xa hA

omit [BitCodec Pt] in
theorem atomicKeyDeserTbl_covers_pkDeserialize (w : Nat) :
    (atomicKeyDeserTbl ℓ Pt w).Covers AtomicPureOp.pkDeserialize := by simp [InlineTbl.Covers, atomicKeyDeserTbl]

omit [BitCodec Pt] in
theorem atomicKeyDeserTbl_bnd84 (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicKeyDeserTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 84 N (fun _ => 88) :=
  singleTbl_bnd (atomicKeyDeserTbl_supp ℓ Pt w)
    (fun _ => le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _))
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨pkDeserFin_length .., wideSum_pkDeserFin hN hwN (by omega) (by omega) ho⟩) le_rfl)

omit [BitCodec Pt] in
theorem atomicKeyDeserTbl_bnd (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicKeyDeserTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 87 N (fun _ => 88) :=
  (atomicKeyDeserTbl_bnd84 ℓ Pt w hw hN hwN s).mono (fun _ _ => le_rfl) le_rfl (by omega) (fun _ => le_rfl)

end Table

end Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps
