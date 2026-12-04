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
# Inline key-serialization entries (`idKeySerialize`, `pkSerialize`, lane L1e)

Untrusted. Inline (macro-free) entries for `idKeySerialize` (`IdKey → B 33`) and `pkSerialize`
(`PK → B 33`) at `16 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineKeySerOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp
  Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps)
open _root_.CryptoGames.LibsignalSession (PublicKey IdentityKey djbType)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase uncastDomBase)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb
  testBit_false_of_lt_pow rdVal rdVal_sb memW memW_other sb_memW_lt sb_memW_field memW_inv)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  rdCode wrCode rd_det wr_det Keep det_paramG fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode step8Code cbodyCode convLoop
  frameV frameV_lt frameV_testBit_zero frameV_testBit_succ convB fix_det step8_det cbodyG)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  encode_bytes_frameF closeCode convExtra wordsFor_le_self div_le_wordsFor div_lt_wordsFor mask_eq)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase bits_le_ten)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB deframe deframe_length)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (flatMap_encode_deframe)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (det_straight_both finPost_cast_base)

/-! ## 1. Codec of `0x05 ‖ 32 key bytes` -/

private theorem djb_prefix_getElem (t : Nat) (ht : t < 9) :
    (true :: BitCodec.encode djbType)[t]'(by simpa using ht) = (11 : Nat).testBit t := by
  interval_cases t <;> rfl

private theorem encode_djb_cons_frameF (l : List (BitVec 8)) (hl : l.length = 32) :
    BitCodec.encode (djbType :: l) =
      (true :: BitCodec.encode djbType) ++ frameF 32 (fun j => (l.flatMap BitCodec.encode).getD j false) := by
  change true :: (BitCodec.encode djbType ++ BitCodec.encode l) = (true :: BitCodec.encode djbType) ++ _
  rw [List.cons_append]; congr 2
  have hfm := flatMap_encode_deframe l; rw [hl] at hfm
  have henc := encode_bytes_frameF l (fun j => (l.flatMap BitCodec.encode).getD j false) fun j hj i hi => by
    rw [hfm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [deframe_length]; omega), Option.getD_some]
    simp only [deframe, List.getElem_ofFn, dB]
    rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rwa [hl] at henc

theorem encode_pk_length (k : PublicKey) : (BitCodec.encode k).length = 256 := by
  change (k.bytes.toList.flatMap BitCodec.encode).length = 256
  rw [flatMap_encode_deframe, k.bytes.toList_length, deframe_length]

theorem encode_idKey_length (k : IdentityKey) : (BitCodec.encode k).length = 256 :=
  encode_pk_length k.publicKey

theorem encode_pk_serialize (k : PublicKey) :
    BitCodec.encode k.serialize =
      (true :: BitCodec.encode djbType) ++ frameF 32 (fun j => (BitCodec.encode k).getD j false) :=
  encode_djb_cons_frameF k.bytes.toList k.bytes.toList_length

/-! ## 2. Offset-9 `convLoop` & 71-instruction finisher -/

@[expose] def keySerOpenCode (w dst : Nat) : List (RAMInstr numRegs) :=
  [.const xB 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 xB, .load xA xA,
   .bin .add xA xA xB, .copy xF regHp, .const u2 298, .store xF u2, .bin .add xD xF xB,
   .const u2 11, .store xD u2, .const u2 (wordsFor w 298 + 1), .bin .add regHp regHp u2,
   .const xW w, .const u2 (w - 1), .bin .shiftLeft xMask xB u2, .bin .sub xMask xMask xB,
   .bin .add xMask xMask xMask, .bin .add xMask xMask xB, .const xB 511, .const xE 256,
   .const xS 0, .const xP 9]

@[expose] def keySerFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  keySerOpenCode w dst ++ (convLoop (oF + 24) ++ closeCode dst)

@[simp] private theorem keySerFin_length (w dst oF : Nat) : (keySerFin w dst oF).length = 71 := rfl

private def keySerM1 (m0 : Nat → Nat) (hp : Nat) : Nat → Nat :=
  Function.update (Function.update m0 hp 298) (hp + 1) 11

private def keySerRs (w fp hp x : Nat) (i : Fin numRegs) : Nat :=
  if i = regHp then hp + (wordsFor w 298 + 1) else if i = regFp then fp
  else if i = xW then w else if i = xMask then 2 ^ w - 1 else if i = xD then hp + 1
  else if i = xA then x + 1 else if i = xE then 256 else if i = xB then 511
  else if i = xF then hp else 0

private def KeySerInv (w a d : Nat) (m0 : Nat → Nat) (rs : Fin numRegs → Nat)
    (q0 : Nat) (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ 32 ∧ c.queries = q0 ∧
  c.data.regs xW = w ∧ c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xA = a ∧
  c.data.regs xD = d ∧ c.data.regs xE = 256 ∧ c.data.regs xB = 511 ∧
  c.data.regs xS = 8 * (32 - k) ∧ c.data.regs xP = 9 + 9 * (32 - k) ∧
  (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i) ∧
  (∀ x, x < d → c.data.mem x = m0 x) ∧
  (∀ t, t < 9 → sb w c.data.mem d t = (11 : Nat).testBit t) ∧
  (∀ u, u < 9 * (32 - k) → sb w c.data.mem d (9 + u) = convB w m0 a u) ∧
  c.data.mem (d + (9 + 9 * (32 - k)) / w) < 2 ^ ((9 + 9 * (32 - k)) % w)

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem keySer_cbody_det (oB : Nat) (hb : BlockAt p oB cbodyCode) (a d : Nat) (m0 : Nat → Nat)
    (rs : Fin numRegs → Nat) (q0 k : Nat) (hw : 16 ≤ w)
    (hfa : Fits w (a + 256 / w + 1)) (hfd : Fits w (d + 297 / w + 1))
    (hsrc : ∀ i, i < 256 → a + i / w < d) :
    DetB (spec := spec) w M p oB 42 (KeySerInv w a d m0 rs q0 (k + 1)) cbodyG
      (fun _ c' => KeySerInv w a d m0 rs q0 k c') 42 := by
  have hw0 : 0 < w := by omega
  have hfS0 : Fits w 256 := fits_two_pow_le hw (by norm_num)
  have hfP0 : Fits w 297 := fits_two_pow_le hw (by norm_num)
  refine det_paramG _ (fun c => c.data.mem) (fun m c => KeySerInv w a d m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    _ _ (fun _ hc => ⟨hc, rfl⟩) fun m => ?_
  by_cases hk : k + 1 ≤ 32
  swap
  · exact (det_vac (spec := spec) (w := w) (M := M) (p := p) oB 42 42 cbodyG (fun _ _ => True)).mono'
      (fun _ hc => hk hc.1.1) (fun _ _ hc _ => (hk hc.1.1).elim) le_rfl
  let j := 32 - (k + 1); let S := 8 * j; let P := 9 + 9 * j
  let g := rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9
  have hfa' : Fits w (a + S / w + 1) := fits_mono hfa (by have := Nat.div_le_div_right (c := w) (show S ≤ 256 by omega); omega)
  have hfd' : Fits w (d + P / w + 1) := fits_mono hfd (by have := Nat.div_le_div_right (c := w) (show P ≤ 297 by omega); omega)
  have hR := (rd_det (spec := spec) (M := M) oB hb.left.left.left a S hw hfa' (fits_mono hfS0 (by omega))).mono'
    (Pre' := fun c => KeySerInv w a d m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (Q' := fun c c' => (c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧ Keep c c' ∧
        c'.data.regs u3 = rdVal w (c.data.mem (a + S / w)) (c.data.mem (a + S / w + 1)) (S % w) 9) ∧
      KeySerInv w a d m0 rs q0 (k + 1) c ∧ c.data.mem = m)
    (fun _ ⟨⟨_, _, hW', hM', hA', _, _, hB', hS', _⟩, _⟩ => ⟨hW', hM', hA', hS', hB'⟩)
    (fun _ _ hc hq => ⟨hq, hc⟩) le_rfl
  have hF := fix_det (spec := spec) (M := M) (p := p) (oB + 19) (by simpa using hb.left.left.right) g hw
  have hRF := det_seq hR hF fun _ _ _ ⟨⟨_, _, hkeep, hu3⟩, ⟨_, _, _, _, _, _, _, hB', _⟩, hm⟩ =>
    ⟨by rw [hkeep xB (by decide)]; exact hB', by rw [hu3, hm]⟩
  have hW := wr_det (spec := spec) (M := M) (oB + 19 + 5) (by simpa using hb.left.right) d P (frameV g) hw (frameV_lt g) hfd' (fits_mono hfP0 (by omega))
  have hRFW := det_seq hRF hW fun _ _ _ ⟨⟨⟨_, hm1, hk1, _⟩, ⟨_, _, hW', _, _, hD', _, _, _, hP', _, _, _, _, hinv⟩, _⟩, ⟨_, hm2, hk2, hu3⟩⟩ =>
    ⟨by rw [hk2 xW (by decide), hk1 xW (by decide)]; exact hW',
     by rw [hk2 xD (by decide), hk1 xD (by decide)]; exact hD',
     by rw [hk2 xP (by decide), hk1 xP (by decide)]; exact hP', hu3, by rw [hm2, hm1]; exact hinv⟩
  have hS := step8_det (spec := spec) (M := M) (oB + 19 + 5 + 14) (by simpa [cbodyCode] using hb.right) P S hw
    (fits_mono hfP0 (by omega)) (fits_mono hfS0 (by omega))
  have hAll := det_seq hRFW hS fun _ _ _ ⟨⟨⟨⟨_, _, hk1, _⟩, ⟨_, _, _, _, _, _, _, _, hS', hP', _⟩, _⟩, ⟨_, _, hk2, _⟩⟩, ⟨_, _, hk3⟩⟩ =>
    ⟨by rw [hk3 xP (by decide), hk2 xP (by decide), hk1 xP (by decide)]; exact hP',
     by rw [hk3 xS (by decide), hk2 xS (by decide), hk1 xS (by decide)]; exact hS'⟩
  refine hAll.mono' (fun _ h => h) (fun c _ _ ⟨⟨⟨⟨⟨hq1, hm1, hk1, _⟩, hI, hm⟩, ⟨hq2, hm2, hk2, _⟩⟩, ⟨hq3, hm3, hk3⟩⟩, ⟨hq4, hm4, hP4, hS4, hk4⟩⟩ _ => ?_) le_rfl
  obtain ⟨_, hq0, hW', hM', hA', hD', hE', hB', _, _, hrs, hlow, hdjb, hcopy, hinv⟩ := hI
  set c3 := execs wrCode (execs fixCode (execs rdCode c))
  have hregs : ∀ i : Fin numRegs, i.val < 11 → i ≠ xP → i ≠ xS → (execs step8Code c3).data.regs i = c.data.regs i :=
    fun i hi h1 h2 => by show (execs step8Code c3).data.regs i = _; rw [hk4 i hi h1 h2, hk3 i hi, hk2 i hi, hk1 i hi]
  have hmemB : (execs step8Code c3).data.mem = memW w m d P (frameV g) := by
    show (execs step8Code c3).data.mem = _; rw [hm4, hm3, hm2, hm1, hm]
  have hlow' : ∀ x, x < d → m x = m0 x := fun x hx => by rw [← hm]; exact hlow x hx
  have hinv' : m (d + P / w) < 2 ^ (P % w) := by rw [← hm]; exact hinv
  refine ⟨by omega, by show (execs step8Code c3).queries = _; rw [hq4, hq3, hq2, hq1, hq0],
    by rw [hregs xW (by decide) (by decide) (by decide)]; exact hW',
    by rw [hregs xMask (by decide) (by decide) (by decide)]; exact hM',
    by rw [hregs xA (by decide) (by decide) (by decide)]; exact hA',
    by rw [hregs xD (by decide) (by decide) (by decide)]; exact hD',
    by rw [hregs xE (by decide) (by decide) (by decide)]; exact hE',
    by rw [hregs xB (by decide) (by decide) (by decide)]; exact hB',
    by show (execs step8Code c3).data.regs xS = _; rw [hS4]; omega,
    by show (execs step8Code c3).data.regs xP = _; rw [hP4]; omega,
    fun i hi h1 h2 => by rw [hregs i hi h2 h1]; exact hrs i hi h1 h2,
    fun x hx => by
      rw [hmemB, memW_other (w := w) m d P (frameV g) x (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
      exact hlow' x hx,
    fun t ht => by rw [hmemB, sb_memW_lt hw0 _ _ _ _ _ (by omega), ← hm]; exact hdjb t ht,
    fun u hu => by
      rw [hmemB]
      by_cases huu : u < 9 * j
      · rw [sb_memW_lt hw0 _ _ _ _ _ (by omega), ← hm]; exact hcopy u (by omega)
      · obtain ⟨t', rfl⟩ : ∃ t', u = 9 * j + t' := ⟨u - 9 * j, by omega⟩
        rw [show 9 + (9 * j + t') = P + t' by omega, sb_memW_field hw0 _ _ _ _ _ (by omega) hinv']
        unfold convB; rw [show (9 * j + t') % 9 = t' by omega, show (9 * j + t') / 9 = j by omega]
        rcases Nat.eq_zero_or_pos t' with rfl | hpos
        · simpa using frameV_testBit_zero g
        · obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
          rw [frameV_testBit_succ g t'' (by omega)]; simp only [show t'' + 1 ≠ 0 by omega, ite_false]
          show (rdVal w (m (a + S / w)) (m (a + S / w + 1)) (S % w) 9).testBit t'' = _
          rw [rdVal_sb hw0 m a S 9 t'' (by omega) (by omega), show 8 * j + (t'' + 1) - 1 = S + t'' by omega]
          unfold sb; rw [hlow' _ (hsrc _ (by omega))],
    by rw [hmemB, show 9 + 9 * (32 - k) = P + 9 by omega]; exact memW_inv hw0 m d P (frameV g) 9 (by omega) (frameV_lt g) hinv'⟩

private theorem keySer_loop_det (oL : Nat) (hb : BlockAt p oL (convLoop oL)) (a d : Nat)
    (m0 : Nat → Nat) (rs : Fin numRegs → Nat) (q0 : Nat) (hw : 16 ≤ w)
    (hfa : Fits w (a + 256 / w + 1)) (hfd : Fits w (d + 297 / w + 1))
    (hsrc : ∀ i, i < 256 → a + i / w < d) :
    ∃ g, DetB (spec := spec) w M p oL 44 (KeySerInv w a d m0 rs q0 32) g
      (fun _ c' => KeySerInv w a d m0 rs q0 0 c') (32 * 44 + 1) := by
  have hbr : p[oL]? = some (.branch (.eq xS xE) (oL + 42 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := cbodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 42]? = some (.jump oL) := by
    have := hb.get (i := 1 + cbodyCode.length) (by simp [convLoop, cbodyCode, rdCode, fixCode, wrCode, step8Code])
    rw [← Nat.add_assoc] at this; simpa [convLoop, cbodyCode, rdCode, fixCode, wrCode, step8Code] using this
  have hbody : BlockAt p (oL + 1) cbodyCode :=
    (show BlockAt p oL ([RAMInstr.branch (.eq xS xE) (oL + 44)] ++ (cbodyCode ++ [.jump oL])) from
      by simpa [convLoop] using hb).right.left
  exact ⟨_, det_loop (spec := spec) (w := w) (M := M) (p := p) (.eq xS xE)
    (KeySerInv w a d m0 rs q0) (gB := cbodyG) hbr hj
    (fun _ _ _ hI => by simpa [KeySerInv, goto] using hI)
    (fun _ _ hI => by simp [condHolds, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1])
    (fun _ _ _ hI => by have := hI.1; simp [condHolds, hI.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1]; omega)
    (fun k => keySer_cbody_det (oL + 1) hbody a d m0 rs q0 k hw hfa hfd hsrc) 32⟩

set_option linter.unusedSimpArgs false in
private theorem keySer_open_det (dst oF : Nat) (hb : BlockAt p oF (keySerOpenCode w dst)) (q0 fp hp x : Nat)
    (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + convExtra 32))
    (hdst : fp + dst + 2 ≤ hp) (hx : x + 1 ≤ hp) :
    DetB (spec := spec) w M p oF 24
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (keySerOpenCode w dst))
      (fun _ c' => KeySerInv w (x + 1) (hp + 1) (keySerM1 m0 hp) (keySerRs w fp hp x) q0 32 c') 24 := by
  have hwf : Fits w w := Nat.lt_two_pow_self
  have hWl := wordsFor_le_self (w := w) (L := 298) (by omega)
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  have hsh : 1 <<< (w - 1) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  have hpw : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmask := mask_eq (w := w) (by omega)
  unfold convExtra at hfit
  exact det_straight_both (keySerOpenCode w dst) oF hb fun c ⟨hq, hfp, hhp, hm, hx0⟩ => by
    refine ⟨?_, ?_⟩
    · exec_simp [keySerOpenCode, hfp, hhp, hm, hfd1, hx0]
      exact ⟨fits_mono hwf (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
        fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega),
        fits_mono hfit (by omega), fits_mono hwf (by omega), fits_mono hfit (by omega),
        fits_mono hfit (by omega), hwf, fits_mono hwf (by omega), by rw [hsh]; exact hpw,
        by rw [hsh]; unfold Fits; omega, by rw [hsh]; unfold Fits; omega,
        by rw [hmask]; unfold Fits; omega, fits_two_pow_le hw (by norm_num),
        fits_two_pow_le hw (by norm_num), fits_mono hwf (by omega), fits_mono hwf (by omega)⟩
    · exec_simp [KeySerInv, keySerOpenCode, hq, hfp, hhp, hm, hfd1, hx0,
        Nat.sub_self, Nat.mul_zero, Nat.add_zero, hmask, le_refl]
      refine ⟨?_, fun _ _ => by simp [keySerM1, Function.update_apply],
        fun t ht => by unfold sb; simp [Nat.div_eq_of_lt (by omega : t < w), Nat.mod_eq_of_lt (by omega : t < w)],
        fun _ hu => absurd hu (Nat.not_lt_zero _),
        by rw [Nat.div_eq_of_lt (by omega : 9 < w), Nat.mod_eq_of_lt (by omega : 9 < w)]; norm_num⟩
      rintro ⟨k, hk⟩ hi h1 h2; simp only at hi
      interval_cases k <;> simp_all [keySerRs, regHp, regFp, Fin.ext_iff]

private def KeySerPost (w hb fp hp dst : Nat) (l : List Bool) (m0 : Nat → Nat) (q0 : Nat)
    (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp + (wordsFor w 298 + 1) ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧ c'.data.mem (fp + dst) = hp ∧
  BlobAt w c'.data.mem hb (c'.data.regs regHp) hp ((true :: BitCodec.encode djbType) ++ frameF 32 (fun j => l.getD j false))

set_option linter.unusedSimpArgs false in
private theorem keySer_close_det (dst oC : Nat) (hb : BlockAt p oC (closeCode dst)) (l : List Bool)
    (hl : l.length = 256) (hbase q0 fp hp x : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w)
    (hfit : Fits w (hp + convExtra 32)) (hdst : fp + dst + 2 ≤ hbase) (hbh : hbase ≤ hp)
    (hxp : x + 1 + wordsFor w l.length ≤ hp) (hunp : unpackWords w m0 (x + 1) l.length = l) :
    DetB (spec := spec) w M p oC 3 (KeySerInv w (x + 1) (hp + 1) (keySerM1 m0 hp) (keySerRs w fp hp x) q0 0)
      (execs (closeCode dst)) (fun _ c' => KeySerPost w hbase fp hp dst l m0 q0 c') 3 := by
  have hw0 : 0 < w := by omega
  unfold convExtra at hfit
  exact det_straight_both (closeCode dst) oC hb fun c ⟨_, hq, _, _, _, _, _, _, _, _, hregs, hlow, hdjb, hsb, htop⟩ => by
    have hfp : c.data.regs regFp = fp := by rw [hregs regFp (by decide) (by decide) (by decide)]; simp [keySerRs, regFp, regHp]
    have hhp : c.data.regs regHp = hp + (wordsFor w 298 + 1) := by rw [hregs regHp (by decide) (by decide) (by decide)]; simp [keySerRs, regFp, regHp]
    have hxF : c.data.regs xF = hp := by rw [hregs xF (by decide) (by decide) (by decide)]; simp [keySerRs, regFp, regHp]
    refine ⟨by exec_simp [closeCode, hfp]; det_fits, ?_⟩
    have hm' : (execs (closeCode dst) c).data.mem = Function.update c.data.mem (fp + dst) hp := by exec_simp [closeCode, hfp, hxF]
    have hhp' : (execs (closeCode dst) c).data.regs regHp = hp + (wordsFor w 298 + 1) := by simp only [regHp] at hhp ⊢; exec_simp [closeCode, hhp]
    have hfp' : (execs (closeCode dst) c).data.regs regFp = fp := by simp only [regFp] at hfp ⊢; exec_simp [closeCode, hfp]
    refine ⟨by rw [execs_queries, hq], hfp', hhp',
      fun a ha hne => by rw [hm', Function.update_of_ne hne, hlow a (by omega)]; simp [keySerM1, Function.update_apply, show a ≠ hp + 1 by omega, show a ≠ hp by omega],
      by rw [hm', Function.update_self], ?_⟩
    rw [hhp']
    have hFL : ((true :: BitCodec.encode djbType) ++ frameF 32 (fun j => l.getD j false)).length = 298 := by
      rw [List.length_append, show (true :: BitCodec.encode djbType).length = 9 from rfl, frameF_length]
    refine ⟨by rw [hm', Function.update_of_ne (by omega), hlow hp (by omega), hFL]; simp [keySerM1, Function.update_apply],
      hbh, by rw [hFL]; omega, ?_⟩
    rw [unpackWords_eq_iff_sb hw0]; intro i hi
    have hsbm : sb w (Function.update c.data.mem (fp + dst) hp) (hp + 1) i = sb w c.data.mem (hp + 1) i := by
      unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < hp + 1 by omega) (Nat.le_add_right _ _)))]
    rw [hm', hsbm]; rw [hFL] at hi
    by_cases hi9 : i < 9
    · rw [List.getElem_append_left (by simp; exact hi9), djb_prefix_getElem i hi9]; exact hdjb i hi9
    · rw [List.getElem_append_right (by simp; omega)]
      obtain ⟨u, rfl⟩ : ∃ u, i = 9 + u := ⟨i - 9, by omega⟩
      simp only [show (true :: BitCodec.encode djbType).length = 9 from rfl, Nat.add_sub_cancel_left]
      rw [frameF_getElem]
      by_cases hu288 : u = 9 * 32
      · subst hu288; simp only [ite_true]; simp only [Nat.sub_zero] at htop; exact testBit_false_of_lt_pow htop le_rfl
      · simp only [hu288, ite_false]; rw [hsb u (by omega)]; unfold convB; split
        · rfl
        · have hj : 8 * (u / 9) + u % 9 - 1 < l.length := by rw [hl]; omega
          have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) l).mp hunp _ hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← hsrc]; unfold sb
          have hlt := lt_of_lt_of_le (Nat.add_lt_add_left (div_lt_wordsFor hw0 hj) _) hxp
          simp [keySerM1, Function.update_apply, show x + 1 + (8 * (u / 9) + u % 9 - 1) / w ≠ hp + 1 by omega,
            show x + 1 + (8 * (u / 9) + u % 9 - 1) / w ≠ hp by omega]

private theorem keySerFin_det (l : List Bool) (hl : l.length = 256) (hbase dst room oF : Nat)
    (hroom : 2 ≤ room) (hw : 16 ≤ w) (hblk : BlockAt p oF (keySerFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 71
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + convExtra 32)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) l) g
      (fun c c' => KeySerPost w hbase (c.data.regs regFp) (c.data.regs regHp) dst l c.data.mem c.queries c')
      (convExtra 32) := by
  have hw0 : 0 < w := by omega
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
      c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x ∧
      (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + convExtra 32)) ∧ BlobAt w m0 hbase hp x l)
    _ (fun _ ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + convExtra 32)) ∧ BlobAt w m0 hbase hp x l
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, -, hbx, hxp, hunp⟩ := hValid
    have hfit' := hfit; unfold convExtra at hfit'
    have hW8 := div_le_wordsFor (w := w) (L := 256) hw0; have hW9 : 297 / w ≤ 297 := Nat.div_le_self _ _
    rw [hl] at hxp
    have hOpenDet := keySer_open_det (spec := spec) (M := M) dst oF hblk.left q0 fp hp x m0 hw hfit (by omega) (by omega)
    obtain ⟨gL, hLoopDet⟩ := keySer_loop_det (spec := spec) (w := w) (M := M) (p := p) (oF + 24)
      hblk.right.left (x + 1) (hp + 1) (keySerM1 m0 hp) (keySerRs w fp hp x) q0 hw
      (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)) (fun i hi => by have := div_lt_wordsFor hw0 hi; omega)
    rw [← hl] at hxp
    have hCloseDet := keySer_close_det (spec := spec) (M := M) dst (oF + 24 + 44) hblk.right.right l hl
      hbase q0 fp hp x m0 hw hfit (by omega) hbh hxp hunp
    have hO2 := det_seq (det_seq hOpenDet hLoopDet fun _ _ _ hq => hq) hCloseDet fun _ _ _ hq => hq.2
    exact ⟨_, hO2.mono' (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
      (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq.2) (by simp only [convExtra]; omega)⟩
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 71 _ id
      (fun _ _ => False)).mono' (fun _ ⟨_, _, _, _, _, hP, hB⟩ => hValid ⟨hP, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

end Det

/-! ## 3. Generic `KeySerSpec`, wide-field accounting, and table -/

section Table

structure KeySerSpec {S : Sig} {O : Ops S} (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  len_eq : ∀ x, (enc b x).length = 256
  eval_eq : ∀ x, enc c (castCodBase hcod (O.eval o (uncastDomBase hdom x))) =
    (true :: BitCodec.encode djbType) ++ frameF 32 (fun j => (enc b x).getD j false)

@[expose] def codeKeySer (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => keySerFin w dst oF)

@[expose] def keySerOp {S : Sig} {O : Ops S} (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (_sp : KeySerSpec enc o) : InlineOp O o where
  code := codeKeySer w; len := (· + 71); req := opReq; x _ := convExtra 32

private theorem uncast_cast_dom {S : Sig} {t : Ty S} {b : S.Base} (h : t = .base b) (v : t.denote) :
    uncastDomBase h (castDomBase h v) = v := by subst h; rfl

private theorem repr_cast_dom {S : Sig} {w hb hp p : Nat} {m : Nat → Nat}
    {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S} {b : S.Base} (h : t = .base b) (v : t.denote) :
    Repr w enc hb hp m t v p → BlobAt w m hb hp p (enc b (castDomBase h v)) := by subst h; exact (·.2.2)

private theorem finPost_cast_cod {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote) (cc cc' : RAMCfg numRegs) :
    FinPost w enc (.base c) hb dst k (castCodBase h v) cc cc' → FinPost w enc tc hb dst k v cc cc' := by
  cases h; exact id

theorem keySerOp_OK {S : Sig} {O : Ops S} (w B : Nat) (hw : 16 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : KeySerSpec enc o) :
    (keySerOp w sp).OK w enc B := fun _M _Γ a ga la ra Xa ⟨hlA, tA, hbA, okA⟩ => by
  refine ⟨fun offs dst oP => by simp only [keySerOp, codeKeySer, codeUn, List.length_append, hlA, keySerFin_length],
    fun ρ => tA ρ + convExtra 32, fun ρ => by have := hbA ρ; simp only [keySerOp, Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [keySerOp, opReq] at hroom; simp only [keySerOp, codeKeySer, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 71 tA (fun _ => convExtra 32) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  let x : S.den sp.b := castDomBase sp.hdom (a.eval ρ)
  obtain ⟨g, hg⟩ := keySerFin_det (spec := spec) (w := w) (M := _M) (p := p)
    (enc sp.b x) (sp.len_eq x) hb_base dst room (oP + la) (by omega) hw (hlA offs (dst + 1) oP ▸ hblk.right)
  have hval := uncast_cast_dom sp.hdom (a.eval ρ) ▸ sp.eval_eq x
  refine ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ =>
      ⟨⟨hw', hb0, hbh, hfit⟩, repr_cast_dom sp.hdom (a.eval ρ) hR⟩)
    (fun c _ ⟨⟨_, _, hb0, _, hbh, hfit, _⟩, _, _⟩ ⟨hq, hfp, hhp, hmem, hdst, hblob⟩ => ?_) le_rfl⟩
  have hWl := wordsFor_le_self (w := w) (L := 298) (by omega)
  refine ⟨hq, finPost_cast_cod sp.hcod ((Expr.op o a).eval ρ) c (g c) ⟨hfp, by rw [hhp]; omega,
    by rw [hhp]; unfold convExtra; omega, hmem, ?_⟩⟩
  have hval' : enc sp.c (castCodBase sp.hcod ((Expr.op o a).eval ρ)) =
      (true :: BitCodec.encode djbType) ++ frameF 32 (fun j => (enc sp.b x).getD j false) := hval
  dsimp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
  have hfit' := hfit; unfold convExtra at hfit'
  rw [hdst, hval', List.length_append, show (true :: BitCodec.encode djbType).length = 9 from rfl, frameF_length]
  exact ⟨by omega, fits_mono hfit' (by omega), hblob⟩

private theorem wideSum_keySerFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hw : 0 < w)
    (hd : dst ≤ N) (ho : oF + 71 ≤ N) : wideSum N (keySerFin w dst oF) ≤ 88 := by
  have hWl := wordsFor_le_self (w := w) (L := 298) hw
  have := bits_le_ten (v := wordsFor w 298 + 1) (by omega)
  widesum_auto

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def idKeySerializeSpec :
    KeySerSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .idKeySerialize where
  b := .idKey; c := .bytes 33; hdom := rfl; hcod := rfl
  len_eq := encode_idKey_length; eval_eq k := encode_pk_serialize k.publicKey

@[expose] def pkSerializeSpec :
    KeySerSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .pkSerialize where
  b := .pk; c := .bytes 33; hdom := rfl; hcod := rfl
  len_eq := encode_pk_length; eval_eq := encode_pk_serialize

@[expose] def atomicKeySerTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .idKeySerialize => some (keySerOp w (idKeySerializeSpec ℓ Pt))
  | .pkSerialize => some (keySerOp w (pkSerializeSpec ℓ Pt))
  | _ => none

theorem atomicKeySerTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicKeySerTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; exact keySerOp_OK w B hw _)

theorem atomicKeySerTbl_covers_idKeySerialize (w : Nat) :
    (atomicKeySerTbl ℓ Pt w).Covers AtomicPureOp.idKeySerialize := by simp [InlineTbl.Covers, atomicKeySerTbl]

theorem atomicKeySerTbl_covers_pkSerialize (w : Nat) :
    (atomicKeySerTbl ℓ Pt w).Covers AtomicPureOp.pkSerialize := by simp [InlineTbl.Covers, atomicKeySerTbl]

theorem atomicKeySerTbl_bnd (w : Nat) (hw : 16 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicKeySerTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 71 N (fun _ => 88) where
  x_le o io h _ := by
    cases o <;> simp only [atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; exact le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right _ _))
  req_le o io h ra := by
    cases o <;> simp only [atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; show max 2 (ra + 1) ≤ ra + 7; omega)
  len_le o io h _ := by
    cases o <;> simp only [atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h <;> (subst h; exact le_rfl)
  genW o io h _ _ _ _ hA := by
    cases o <;> simp only [atomicKeySerTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨keySerFin_length .., wideSum_keySerFin hN hwN (by omega) (by omega) ho⟩) le_rfl)

end Table

end Computational.Proofs.WordRAM.Compile.InlineKeySerOps
