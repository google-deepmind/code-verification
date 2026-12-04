/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `wireInnerBytes` (`B 32 → .opt (B 32)`, lane L1b)

Untrusted. Macro-free Word-RAM entry for `AtomicPureOp.wireInnerBytes` (`cost = 96`, `eval = e2eWireInnerBytes`), at `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWireInner

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  e2eDecodePreKeyMsg e2eWireInnerBytes)
open _root_.CryptoVerification.E2E (PreKeyMessageFields wirePrekey wireWhisper)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil execs_queries exec_queries)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5 copyLoop fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (wordsFor_le_self)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl_take fl_drop SegSt seg_loop)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_take gD_drop blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisper_flag_zero_iff whisperFinOpt whisperFinOpt_det)
open Computational.Proofs.WordRAM.Compile.Templates.PreKeyParse (eq_bytes_of_e2eDecodePreKeyMsg
  inner_len_lt_bytes PkSt runFrom runFrom_pk_decode_some runFrom_pk_decode_none PkPreEnd PkRealizes
  pkParse pkParse_length pkParse_det det_seq_ex ite_else_blk ite_then_blk ite_true_ex ite_false_ex wideSum_pkParse)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r det_straight_both singleTbl_OK singleTbl_bnd)

/-! ## 1. Pure `wireInnerBytes` characterization & slice bit-stream extraction -/

theorem wireInnerBytes_eval_prekey (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (m : PreKeyMessageFields) (h : e2eDecodePreKeyMsg bs = some m) :
    (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = some m.inner := by
  have hlt : m.inner.length < bs.length := eq_bytes_of_e2eDecodePreKeyMsg h ▸ inner_len_lt_bytes m
  change e2eWireInnerBytes bs = some m.inner
  simp [e2eWireInnerBytes, h, List.take_of_length_le (Nat.le_of_lt hlt)]

theorem wireInnerBytes_eval_whisper (ℓ : Nat) (Pt : Type) (body : List (BitVec 8))
    (h : e2eDecodePreKeyMsg (wireWhisper :: body) = none) :
    (atomicPureOps ℓ Pt).eval .wireInnerBytes (wireWhisper :: body) = some body := by
  change e2eWireInnerBytes (wireWhisper :: body) = some body; simp [e2eWireInnerBytes, h]

theorem wireInnerBytes_eval_none (ℓ : Nat) (Pt : Type) (bs : List (BitVec 8))
    (hpk : e2eDecodePreKeyMsg bs = none) (hwh : ¬ ∃ body, bs = wireWhisper :: body) :
    (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = none := by
  change e2eWireInnerBytes bs = none; unfold e2eWireInnerBytes; rw [hpk]
  cases bs with
  | nil => rfl
  | cons t body =>
    by_cases ht : t = wireWhisper
    · exact (hwh ⟨body, congrArg (· :: body) ht⟩).elim
    · simp [ht]

private theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by omega), ← gD_drop, ← fl_drop,
    ← gD_take (n := 9 * slice.length) hi, ← fl_take, hslice, ← enc_gD_fl slice hi]

private theorem whisper_and_lt (a : Nat) : a &&& 511 < 512 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
private theorem whisper_xor_lt (a : Nat) : (a &&& 511) ^^^ 5 < 512 := Nat.xor_lt_two_pow (n := 9) (whisper_and_lt a) (by norm_num)

/-! ## 2. Code & deterministic blocks -/

@[expose] def wireInnerX (n : Nat) : Nat := 40 * n + 3500

@[expose] def wireInnerLd (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .const u1 dst, .bin .add u1 regFp u1, .bin .add xA u1 u5, .load xA xA]

@[expose] def wireInnerWhisperChk : List (RAMInstr numRegs) :=
  [.load u4 xA, .bin .and u4 u4 xB, .const u5 5, .bin .xor u4 u4 u5, .const xS 9, .bin .sub u3 xS xE, .bin .add u3 u3 u4]

@[expose] def wireInnerPrekeySel : List (RAMInstr numRegs) :=
  [.const u1 4, .bin .add u1 regHp u1, .load xS u1, .const u4 5, .bin .add u4 regHp u4, .load u4 u4,
   .const u2 9, .bin .mul u2 u4 u2, .bin .add xE xS u2, .const u3 0]

@[expose] def wireInnerSel (o : Nat) : List (RAMInstr numRegs) :=
  [.const u2 22] ++ iteCode (.eq xD u2) wireInnerWhisperChk wireInnerPrekeySel (o + 1)

@[expose] def wireInnerNone (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u1 dst, .bin .add u1 regFp u1, .store u1 u4]

@[expose] def wireInnerOptSetup : List (RAMInstr numRegs) :=
  [.const u5 1, .copy xF regHp, .bin .add regHp regHp u5, .store xF regHp, .bin .sub u3 xE xS,
   .bin .add u3 u3 u5, .store regHp u3, .bin .add xD regHp u5, .const xP 0, .store xD xP]

@[expose] def wireInnerSome (dst oS : Nat) : List (RAMInstr numRegs) :=
  wireInnerOptSetup ++ (copyLoop (oS + 10) ++ whisperFinOpt dst)

@[expose] def wireInnerOut (dst o : Nat) : List (RAMInstr numRegs) :=
  [.const u4 0] ++ iteCode (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1)

@[expose] def wireInnerFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  wireInnerLd dst ++ pkParse w (oF + 5) ++ wireInnerSel (oF + 176) ++ wireInnerOut dst (oF + 196)

@[simp] theorem wireInnerLd_length (dst : Nat) : (wireInnerLd dst).length = 5 := rfl
@[simp] theorem wireInnerWhisperChk_length : wireInnerWhisperChk.length = 7 := rfl
@[simp] theorem wireInnerPrekeySel_length : wireInnerPrekeySel.length = 10 := rfl
@[simp] theorem wireInnerSel_length (o : Nat) : (wireInnerSel o).length = 20 := rfl
@[simp] theorem wireInnerNone_length (dst : Nat) : (wireInnerNone dst).length = 3 := rfl
@[simp] theorem wireInnerOptSetup_length : wireInnerOptSetup.length = 10 := rfl
@[simp] theorem wireInnerSome_length (dst oS : Nat) : (wireInnerSome dst oS).length = 58 := rfl
@[simp] theorem wireInnerOut_length (dst o : Nat) : (wireInnerOut dst o).length = 64 := rfl
@[simp] theorem wireInnerFin_length (w dst oF : Nat) : (wireInnerFin w dst oF).length = 260 := by simp [wireInnerFin]

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

@[expose] def WireSelSt (w fp hp x S E flag : Nat) (m0 : Nat → Nat) (q0 : Nat) (c : RAMCfg numRegs) : Prop :=
  c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xW = w ∧
  c.data.regs xMask = 2 ^ w - 1 ∧ c.data.regs xB = 511 ∧ c.data.regs xA = x + 1 ∧
  c.data.regs xS = S ∧ c.data.regs xE = E ∧ c.data.regs u3 = flag ∧ (∀ z, z < hp → c.data.mem z = m0 z)

theorem wireSelSt_goto {fp hp x S E flag : Nat} {m0 : Nat → Nat} {q0 : Nat}
    (c : RAMCfg numRegs) (pc' : Nat) (h : WireSelSt w fp hp x S E flag m0 q0 c) :
    WireSelSt w fp hp x S E flag m0 q0 (goto c pc') := by simpa [WireSelSt] using h

@[expose] def WireInnerPost {ℓ : Nat} {Pt : Type} (w : Nat)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hb fp hp dst : Nat) (bs : List (BitVec 8)) (m0 : Nat → Nat) (q0 : Nat) (c' : RAMCfg numRegs) : Prop :=
  c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + wireInnerX bs.length ∧
  (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
  Repr (S := atomicSig ℓ Pt) w enc hb (c'.data.regs regHp) c'.data.mem (.opt (.base (.bytes 32)))
    ((atomicPureOps ℓ Pt).eval .wireInnerBytes bs) (c'.data.mem (fp + dst))

theorem wireInnerPost_goto {ℓ : Nat} {Pt : Type}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {hb fp hp dst : Nat} {bs : List (BitVec 8)} {m0 : Nat → Nat} {q0 : Nat}
    (c : RAMCfg numRegs) (pc' : Nat) (h : WireInnerPost (ℓ := ℓ) (Pt := Pt) w enc hb fp hp dst bs m0 q0 c) :
    WireInnerPost (ℓ := ℓ) (Pt := Pt) w enc hb fp hp dst bs m0 q0 (goto c pc') := by simpa [WireInnerPost] using h

set_option linter.unusedSimpArgs false in
theorem wireInnerLd_det (dst oF : Nat) (hb : BlockAt p oF (wireInnerLd dst))
    (q0 fp hp x extra : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfit : Fits w (hp + extra)) (hdst : fp + dst + 2 ≤ hp) :
    DetB (spec := spec) w M p oF 5
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
      (execs (wireInnerLd dst))
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧ c'.data.regs xA = x ∧ c'.data.mem = m0) 5 := by
  have hfd1 : fp + dst + 1 = fp + (dst + 1) := by omega
  exact det_straight_both (wireInnerLd dst) oF hb fun c ⟨hq, hfp, hhp, hm, hx0⟩ =>
    ⟨by exec_simp [wireInnerLd, hfp]; det_fits,
     by exec_simp [wireInnerLd, hq, hfp, hhp, hm, hfd1, hx0]⟩

set_option linter.unusedSimpArgs false in
private theorem pkRealizes_set_u2 (o : Nat) (hb : BlockAt p o [.const u2 22])
    (fp hp x N_c q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w) :
    ∃ g, DetB (spec := spec) w M p o 1 (PkRealizes w fp hp x N_c m0 q0 sf) g
      (fun _ c1 => PkPreEnd w fp hp x N_c m0 q0 sf c1 ∧ c1.data.regs u2 = 22) 1 :=
  ⟨_, det_straight_both [.const u2 22] o hb fun _ ⟨⟨hq, hfp, hhp, hW, hM, hB, hxA, hxE, hxD, hxS, hxP, hxF, hlow, hsl⟩, _⟩ =>
    ⟨by exec_simp []; exact fits_two_pow_le hw (by norm_num),
     by exec_simp [PkPreEnd, hq, hfp, hhp, hW, hM, hB, hxA, hxE, hxD, hxS, hxP, hxF]; exact ⟨hlow, hsl⟩⟩⟩

set_option linter.unusedSimpArgs false in
private theorem wireSelSt_set_u4 (o : Nat) (hb : BlockAt p o [.const u4 0])
    (fp hp x S E flag q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) :
    ∃ g, DetB (spec := spec) w M p o 1 (WireSelSt w fp hp x S E flag m0 q0) g
      (fun _ c1 => WireSelSt w fp hp x S E flag m0 q0 c1 ∧ c1.data.regs u4 = 0) 1 :=
  ⟨_, det_straight_both [.const u4 0] o hb fun _ ⟨hq, hfp, hhp, hW, hM, hB, hxA, hxS, hxE, hu3, hlow⟩ =>
    ⟨by exec_simp []; exact fits_two_pow_le hw (by norm_num),
     by exec_simp [WireSelSt, hq, hfp, hhp, hW, hM, hB, hxA, hxS, hxE, hu3]; exact hlow⟩⟩

set_option linter.unusedSimpArgs false in
theorem wireInnerSel_prekey_det (o : Nat) (hb : BlockAt p o (wireInnerSel o))
    (fp hp x N_c pos len q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hst22 : sf.core.st = 22) (hs4 : sf.slots 4 = 9 * pos) (hs5 : sf.slots 5 = len)
    (hle : pos + len ≤ N_c) (hfh : Fits w (hp + 10)) (hfLx : Fits w (9 * N_c + 1)) :
    ∃ g, DetB (spec := spec) w M p o 20 (PkRealizes w fp hp x N_c m0 q0 sf) g
      (fun _ c' => WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * len) 0 m0 q0 c') 13 := by
  have hb0 : BlockAt p o ([RAMInstr.const u2 22] ++ iteCode (.eq xD u2) wireInnerWhisperChk wireInnerPrekeySel (o + 1)) := hb
  have hT : DetB (spec := spec) w M p (o + 1 + 7 + 2) 10 (PkPreEnd w fp hp x N_c m0 q0 sf) (execs wireInnerPrekeySel)
      (fun _ c' => WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * len) 0 m0 q0 c') 10 :=
    det_straight_both (spec := spec) (w := w) (M := M) wireInnerPrekeySel (o + 1 + 7 + 2) (ite_then_blk hb0.right)
      (P := PkPreEnd w fp hp x N_c m0 q0 sf)
      (Q := fun _ c' => WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * len) 0 m0 q0 c')
      fun c1 ⟨hq, hfp, hhp, hW, hM, hB, hxA, _, _, _, _, _, hlow, hsl⟩ => by
        have hm4 : c1.data.mem (hp + 4) = 9 * pos := by rw [hsl 4, hs4]
        have hm5 : c1.data.mem (hp + 5) = len := by rw [hsl 5, hs5]
        refine ⟨by exec_simp [wireInnerPrekeySel, hhp, hm4, hm5]; and_intros <;> (first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by omega) | exact fits_mono hfLx (by omega)), ?_⟩
        exec_simp [WireSelSt, wireInnerPrekeySel, hq, hfp, hhp, hW, hM, hB, hxA, hm4, hm5]
        exact ⟨by omega, hlow⟩
  have h2 : ∃ g, DetB (spec := spec) w M p (o + 1) 19
      (fun c1 => PkPreEnd w fp hp x N_c m0 q0 sf c1 ∧ c1.data.regs u2 = 22) g
      (fun _ c' => WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * len) 0 m0 q0 c') 12 :=
    ite_true_ex (.eq xD u2) wireInnerWhisperChk wireInnerPrekeySel (o + 1) hb0.right ⟨_, hT⟩
      (fun _ _ ⟨hp0, hu2⟩ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu2, hst22])
      (fun _ _ ⟨hp0, _⟩ => by simpa [PkPreEnd, goto] using hp0)
  exact det_seq_ex (pkRealizes_set_u2 o hb0.left fp hp x N_c q0 m0 sf hw) h2 le_rfl

set_option linter.unusedSimpArgs false in
theorem wireInnerSel_whisper_det (o : Nat) (hb : BlockAt p o (wireInnerSel o))
    (fp hp x N_c q0 : Nat) (m0 : Nat → Nat) (sf : PkSt) (hw : 16 ≤ w)
    (hst23 : sf.core.st = 23) (hx : x + 2 ≤ hp) :
    let flag := (9 - 9 * N_c) + ((m0 (x + 1) &&& 511) ^^^ 5)
    ∃ g, DetB (spec := spec) w M p o 20 (PkRealizes w fp hp x N_c m0 q0 sf) g
      (fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c') 10 := by
  intro flag; have hand := whisper_and_lt (m0 (x + 1)); have hxor := whisper_xor_lt (m0 (x + 1))
  have hb0 : BlockAt p o ([RAMInstr.const u2 22] ++ iteCode (.eq xD u2) wireInnerWhisperChk wireInnerPrekeySel (o + 1)) := hb
  have hE : DetB (spec := spec) w M p (o + 1 + 1) 7 (PkPreEnd w fp hp x N_c m0 q0 sf) (execs wireInnerWhisperChk)
      (fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c') 7 :=
    det_straight_both (spec := spec) (w := w) (M := M) wireInnerWhisperChk (o + 1 + 1) (ite_else_blk hb0.right)
      (P := PkPreEnd w fp hp x N_c m0 q0 sf)
      (Q := fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c')
      fun c1 ⟨hq, hfp, hhp, hW, hM, hB, hxA, hxE, _, _, _, _, hlow, _⟩ => by
        have hm1 : c1.data.mem (x + 1) = m0 (x + 1) := hlow (x + 1) (by omega)
        refine ⟨by exec_simp [wireInnerWhisperChk, hxA, hB, hxE, hm1]; det_fits, ?_⟩
        exec_simp [WireSelSt, wireInnerWhisperChk, flag, hq, hfp, hhp, hW, hM, hB, hxA, hxE, hm1]; exact hlow
  have h2 : ∃ g, DetB (spec := spec) w M p (o + 1) 19
      (fun c1 => PkPreEnd w fp hp x N_c m0 q0 sf c1 ∧ c1.data.regs u2 = 22) g
      (fun _ c' => WireSelSt w fp hp x 9 (9 * N_c) flag m0 q0 c') 9 :=
    ite_false_ex (.eq xD u2) wireInnerWhisperChk wireInnerPrekeySel (o + 1) hb0.right wireSelSt_goto ⟨_, hE⟩
      (fun _ _ ⟨hp0, hu2⟩ => by simp [condHolds, hp0.2.2.2.2.2.2.2.2.1, hu2, hst23])
      (fun _ _ ⟨hp0, _⟩ => by simpa [PkPreEnd, goto] using hp0)
  exact det_seq_ex (pkRealizes_set_u2 o hb0.left fp hp x N_c q0 m0 sf hw) h2 le_rfl

set_option linter.unusedSimpArgs false in
theorem wireInnerOptSetup_det (oS : Nat) (hb : BlockAt p oS wireInnerOptSetup)
    (fp hp x pos len q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hfLb : Fits w (9 * len + 1)) (hfh : Fits w (hp + 2)) :
    DetB (spec := spec) w M p oS 10 (WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * len) 0 m0 q0) (execs wireInnerOptSetup)
      (fun _ c' => SegSt w fp (hp + 1) (9 * len + 1) (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 c' ∧
        c'.data.regs xA = x + 1 ∧ c'.data.regs xS = 9 * pos ∧ c'.data.regs xE = 9 * pos + 9 * len ∧ c'.data.regs xF = hp) 10 :=
  det_straight_both wireInnerOptSetup oS hb fun _ ⟨hq, hfp, hhp, hW, hM, hB, hxA, hxS, hxE, _, hlow⟩ => by
    refine ⟨by exec_simp [wireInnerOptSetup, hhp, hxS, hxE]; and_intros <;> first | exact fits_two_pow_le hw (by omega) | exact fits_mono hfh (by omega) | exact fits_mono hfLb (by omega), ?_⟩
    exec_simp [SegSt, wireInnerOptSetup, hq, hfp, hhp, hW, hM, hB, hxA, hxS, hxE]
    refine ⟨fun z hz => ?_, by rw [ite_eq_right (by omega)]; omega, fun _ hi => by omega, by simp⟩
    by_cases hzh : z = hp
    · subst hzh; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hzh, ite_eq_right hzh]; exact hlow z (by omega)

theorem wireInnerSome_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs slice : List (BitVec 8)) (heval : (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = some slice)
    (hbase dst oS fp hp x pos q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hb : BlockAt p oS (wireInnerSome dst oS))
    (hdst : fp + dst < hbase) (hhb : hbase ≤ hp) (hfit : Fits w (hp + wireInnerX bs.length))
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hle : pos + slice.length ≤ bs.length)
    (hslice : (bs.drop pos).take slice.length = slice) :
    ∃ g, DetB (spec := spec) w M p oS 58 (WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0) g
      (fun _ c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c')
      (38 * slice.length + 21) := by
  have hw0 : 0 < w := by omega
  obtain ⟨_, _, hxh⟩ := blob_facts hw0 hBlob
  have hz_src := Nat.zero_le (9 * bs.length / w)
  have hd_src := Nat.div_le_self (9 * bs.length) w; have hd_dst := Nat.div_le_self (9 * slice.length) w
  have hfit' := hfit; unfold wireInnerX at hfit'; let Lb := 9 * slice.length + 1
  have hSet := wireInnerOptSetup_det (spec := spec) (M := M) oS hb.left fp hp x pos slice.length q0 m0 hw
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega))
  have hsrc : ∀ i, i < 9 * pos + 9 * slice.length → x + 1 + i / w < hp := fun i hi => by
    have := Nat.div_le_div_right (c := w) (show i ≤ 9 * bs.length by omega); omega
  obtain ⟨gL, hLoop⟩ := seg_loop (spec := spec) (M := M) (oS + 10) hb.right.left fp (hp + 1) Lb
    (Function.update m0 hp (hp + 1)) q0 (fun _ => false) 0 (x + 1) (9 * pos) slice.length hp hw
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by have := Nat.div_le_div_right (c := w) (show 9 * pos + 9 * slice.length ≤ 9 * bs.length by omega); omega))
    (fits_mono hfit' (by omega)) (fits_mono hfit' (by rw [Nat.zero_add]; omega)) (fun i hi => Nat.lt_succ_of_lt (hsrc i hi))
  have hFin := whisperFinOpt_det (spec := spec) (M := M) (oS + 10 + 38) dst hb.right.right fp (hp + 1) Lb hp hw
    (by dsimp only [Lb]; omega) (fits_mono hfit' (by dsimp only [Lb]; omega)) (fits_mono hfit' (by omega))
    (fits_mono hfit' (by show (hp + 1) + (9 * slice.length) / w + 1 + 1 ≤ _; omega))
  have hA2 := det_seq (det_seq hSet hLoop fun _ _ _ hq => hq) hFin fun _ _ _ ⟨_, ⟨_, hF', hH', hW', _, _, _, _, _, hhd, _, _⟩, hxF'⟩ => ⟨hF', hH', hW', hxF', hhd⟩
  refine ⟨_, hA2.mono' (fun _ h => h) (fun c _ _ ⟨⟨_, ⟨hq1, _, _, _, _, _, _, _, hlow1, hhd1, hbits1, hinv1⟩, _⟩, hq2, hF2, hH2, hm2⟩ => ?_) (by omega)⟩
  have hWl := wordsFor_le_self (w := w) (L := Lb) hw0; have hLb_enc : (BitCodec.encode slice).length = Lb := enc_len slice
  refine ⟨by rw [hq2, hq1], hF2, by rw [hH2]; omega,
    by rw [hH2]; show (hp + 1) + 1 + wordsFor w Lb ≤ hp + wireInnerX bs.length; unfold wireInnerX; dsimp only [Lb] at hWl ⊢; omega,
    fun a ha hne => by rw [hm2, Function.update_of_ne hne, hlow1 a (by omega), Function.update_of_ne (by omega)], ?_⟩
  rw [heval]
  have hm_hp : Function.update (gL (execs wireInnerOptSetup c)).data.mem (fp + dst) hp hp = hp + 1 := by
    rw [Function.update_of_ne (by omega), hlow1 hp (by omega), Function.update_self]
  simp only [Computational.Proofs.WordRAM.Compile.Interface.Repr]
  rw [hH2, hm2, Function.update_self, hm_hp]
  refine ⟨by omega, hhb, by omega, by omega, by change Fits w (BitCodec.encode slice).length; rw [hLb_enc]; exact fits_mono hfit' (by dsimp only [Lb]; omega),
    by change _ = (BitCodec.encode slice).length; rw [Function.update_of_ne (by omega), hhd1, hLb_enc],
    by omega, by change _ + _ + wordsFor w (BitCodec.encode slice).length ≤ _; rw [hLb_enc], ?_⟩
  change unpackWords w _ _ (BitCodec.encode slice).length = BitCodec.encode slice
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb_enc] at hi
  have hsbm : sb w (Function.update (gL (execs wireInnerOptSetup c)).data.mem (fp + dst) hp) ((hp + 1) + 1) i =
      sb w (gL (execs wireInnerOptSetup c)).data.mem ((hp + 1) + 1) i := by
    unfold sb; rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (show fp + dst < (hp + 1) + 1 by omega) (Nat.le_add_right _ _)))]
  have hgd : (BitCodec.encode slice)[i]'(by rw [hLb_enc]; exact hi) = (BitCodec.encode slice).getD i false := by
    simp [List.getD, List.getElem?_eq_getElem (by rw [hLb_enc]; exact hi)]
  rw [hsbm, hgd]
  by_cases hi9 : i < 9 * slice.length
  · have hb1 := hbits1 i (by omega); beta_reduce at hb1; rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero]
    have hsbm1 : sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 * pos + i) = sb w m0 (x + 1) (9 * pos + i) := by
      unfold sb; rw [Function.update_of_ne (Nat.ne_of_lt (hsrc (9 * pos + i) (by omega)))]
    rw [hsbm1, sb_slice_eq hw0 hBlob hle hslice hi9]
  · obtain rfl : i = 9 * slice.length := by dsimp only [Lb] at hi; omega
    rw [enc_gD_last slice]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl

set_option linter.unusedSimpArgs false in
theorem wireInnerNone_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs : List (BitVec 8)) (heval : (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = none)
    (hbase dst oN fp hp x S E flag q0 : Nat) (m0 : Nat → Nat) (hb : BlockAt p oN (wireInnerNone dst))
    (hdst : fp + dst < hp) (hfh : Fits w hp) :
    DetB (spec := spec) w M p oN 3 (fun c => WireSelSt w fp hp x S E flag m0 q0 c ∧ c.data.regs u4 = 0)
      (execs (wireInnerNone dst))
      (fun _ c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') 3 :=
  det_straight_both (wireInnerNone dst) oN hb fun _ ⟨⟨hq, hfp, hhp, _, _, _, _, _, _, _, hlow⟩, hu4⟩ => by
    refine ⟨by exec_simp [wireInnerNone, hfp]; det_fits, ?_⟩
    exec_simp [WireInnerPost, wireInnerNone, hq, hfp, hhp, hu4, le_refl]
    refine ⟨by omega, fun a ha hne => by rw [ite_eq_right hne]; exact hlow a ha, ?_⟩
    change AtomicPureOp.eval ℓ Pt .wireInnerBytes bs = none at heval; rw [heval]; rfl

theorem wireInnerOut_some_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs slice : List (BitVec 8)) (heval : (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = some slice)
    (hbase dst o fp hp x pos q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hb : BlockAt p o (wireInnerOut dst o))
    (hdst : fp + dst < hbase) (hhb : hbase ≤ hp) (hfit : Fits w (hp + wireInnerX bs.length))
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs)) (hle : pos + slice.length ≤ bs.length)
    (hslice : (bs.drop pos).take slice.length = slice) :
    ∃ g, DetB (spec := spec) w M p o 64 (WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0) g
      (fun _ c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c')
      (38 * slice.length + 24) := by
  have hb0 : BlockAt p o ([RAMInstr.const u4 0] ++ iteCode (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1)) := hb
  have h2 : ∃ g, DetB (spec := spec) w M p (o + 1) 63
      (fun c1 => WireSelSt w fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 m0 q0 c1 ∧ c1.data.regs u4 = 0) g
      (fun _ c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') (38 * slice.length + 23) :=
    ite_true_ex (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1) hb0.right
      (wireInnerSome_det (spec := spec) (M := M) ℓ Pt bs slice heval hbase dst (o + 6) fp hp x pos q0 m0 hw (ite_then_blk hb0.right) hdst hhb hfit hBlob hle hslice)
      (fun _ _ ⟨hsel, hu4⟩ => by simp [condHolds, hsel.2.2.2.2.2.2.2.2.2.1, hu4])
      (fun c _ ⟨hsel, _⟩ => wireSelSt_goto c _ hsel)
  exact det_seq_ex (wireSelSt_set_u4 o hb0.left fp hp x (9 * pos) (9 * pos + 9 * slice.length) 0 q0 m0 hw) h2 (by omega)

theorem wireInnerOut_none_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs : List (BitVec 8)) (heval : (atomicPureOps ℓ Pt).eval .wireInnerBytes bs = none)
    (hbase dst o fp hp x S E flag q0 : Nat) (m0 : Nat → Nat) (hw : 16 ≤ w) (hb : BlockAt p o (wireInnerOut dst o))
    (hnz : flag ≠ 0) (hdst : fp + dst < hp) (hfh : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 64 (WireSelSt w fp hp x S E flag m0 q0) g
      (fun _ c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') 6 := by
  have hb0 : BlockAt p o ([RAMInstr.const u4 0] ++ iteCode (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1)) := hb
  have h2 : ∃ g, DetB (spec := spec) w M p (o + 1) 63
      (fun c1 => WireSelSt w fp hp x S E flag m0 q0 c1 ∧ c1.data.regs u4 = 0) g
      (fun _ c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') 5 :=
    ite_false_ex (.eq u3 u4) (wireInnerNone dst) (wireInnerSome dst (o + 6)) (o + 1) hb0.right wireInnerPost_goto
      ⟨_, wireInnerNone_det (spec := spec) (M := M) ℓ Pt bs heval hbase dst (o + 2) fp hp x S E flag q0 m0 (ite_else_blk hb0.right) hdst hfh⟩
      (fun _ _ ⟨hsel, hu4⟩ => by simp only [condHolds, hsel.2.2.2.2.2.2.2.2.2.1, hu4, decide_eq_false_iff_not]; exact hnz)
      (fun c _ ⟨hsel, hu4⟩ => ⟨wireSelSt_goto c _ hsel, hu4⟩)
  exact det_seq_ex (wireSelSt_set_u4 o hb0.left fp hp x S E flag q0 m0 hw) h2 (by omega)

theorem wireInnerFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt] (bs : List (BitVec 8))
    (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (wireInnerFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 260
      (fun c => (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + wireInnerX bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
        (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (wireInnerX bs.length) := by
  have hw0 : 0 < w := by omega
  have hw16 : 16 ≤ w := by omega
  have hb0 : BlockAt p oF (((wireInnerLd dst ++ pkParse w (oF + 5)) ++ wireInnerSel (oF + 176)) ++ wireInnerOut dst (oF + 196)) := hblk
  have hbSel : BlockAt p (oF + 176) (wireInnerSel (oF + 176)) := by simpa only [List.length_append, wireInnerLd_length, pkParse_length] using hb0.left.right
  have hbOut : BlockAt p (oF + 196) (wireInnerOut dst (oF + 196)) := by simpa only [List.length_append, wireInnerLd_length, pkParse_length, wireInnerSel_length] using hb0.right
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
      m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + wireInnerX bs.length)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs))
    _ (fun _ ⟨hP, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + wireInnerX bs.length)) ∧
      BlobAt w m0 hbase hp x (BitCodec.encode bs)
  · obtain ⟨⟨hdr, _, hbh, hfit⟩, hBlob⟩ := hValid
    obtain ⟨hLx, _, hxh⟩ := blob_facts hw0 hBlob
    have hz_src := Nat.zero_le (9 * bs.length / w); have hfit' := hfit; unfold wireInnerX at hfit'
    have h12 := det_seq_ex
      (⟨_, wireInnerLd_det (spec := spec) (M := M) dst oF hb0.left.left.left q0 fp hp x (wireInnerX bs.length) m0 hw16 hfit (by omega)⟩ :
        ∃ g, DetB (spec := spec) w M p oF 5
          (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x) g
          (fun _ c1 => c1.queries = q0 ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧ c1.data.regs xA = x ∧ c1.data.mem = m0) 5)
      (pkParse_det (spec := spec) (M := M) (oF + 5) hb0.left.left.right hbase fp hp x q0 bs m0 hw hBlob (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)))
      (t := bs.length + 3355) (by omega)
    let F := 43 + bs.length / 128; let sf := runFrom F bs.length bs (PkSt.init m0 hp)
    have finish : ∀ {gF}, DetB (spec := spec) w M p oF 260
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x) gF
        (fun _ c' => WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase fp hp dst bs m0 q0 c') (wireInnerX bs.length) →
        ∃ g, DetB (spec := spec) w M p oF 260
          (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧
            m0 (fp + (dst + 1)) = x ∧ (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧ Fits w (hp + wireInnerX bs.length)) ∧
            BlobAt w m0 hbase hp x (BitCodec.encode bs)) g
          (fun c c' => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem) = (q0, fp, hp, x, m0) →
            WireInnerPost (ℓ := ℓ) (Pt := Pt) w (@sEnc (atomicSig ℓ Pt) _) hbase
              (c.data.regs regFp) (c.data.regs regHp) dst bs c.data.mem c.queries c') (wireInnerX bs.length) :=
      fun hgF => ⟨_, hgF.mono' (fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
        (fun _ _ ⟨hq0, hfp, hhp, hm, _⟩ hq _ => by rw [hq0, hfp, hhp, hm]; exact hq) le_rfl⟩
    cases hdec : e2eDecodePreKeyMsg bs with
    | some m =>
      obtain ⟨hcore, hslots⟩ := runFrom_pk_decode_some (F := F) rfl hdec m0 hp le_rfl
      obtain ⟨innerPos, hs4, hle, hslice⟩ := hslots.2.2.2.2.1
      have h123 := det_seq_ex h12 (wireInnerSel_prekey_det (spec := spec) (M := M) (oF + 176) hbSel fp hp x bs.length innerPos
        m.inner.length q0 m0 sf hw16 (by rw [hcore]) hs4 hslots.2.2.2.2.2.1 hle (fits_mono hfit' (by omega)) (fits_mono hfit' (by omega)))
        (t := bs.length + 3368) (by omega)
      obtain ⟨_, hgF⟩ := det_seq_ex (o := oF) (la := 196) (lb := 64) h123
        (wireInnerOut_some_det (spec := spec) (M := M) ℓ Pt bs m.inner (wireInnerBytes_eval_prekey ℓ Pt bs m hdec) hbase dst
          (oF + 196) fp hp x innerPos q0 m0 hw16 hbOut (by omega) hbh hfit hBlob hle hslice)
        (t := wireInnerX bs.length) (by unfold wireInnerX; omega)
      exact finish hgF
    | none =>
      have h123 := det_seq_ex h12 (wireInnerSel_whisper_det (spec := spec) (M := M) (oF + 176) hbSel fp hp x bs.length q0 m0 sf hw16
        (runFrom_pk_decode_none (F := F) rfl hdec m0 hp le_rfl) (by omega)) (t := bs.length + 3365) (by omega)
      have hflag_eq : (9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5) =
          (10 - (BitCodec.encode bs).length) + ((m0 (x + 1) &&& 511) ^^^ 5) := by rw [enc_len]; omega
      by_cases hWh : ∃ body, bs = wireWhisper :: body
      · obtain ⟨body, rfl⟩ := hWh
        have hflag0 : (9 - 9 * (wireWhisper :: body).length) + ((m0 (x + 1) &&& 511) ^^^ 5) = 0 := by
          rw [hflag_eq]; exact (whisper_flag_zero_iff hw16 m0 (x + 1) (wireWhisper :: body) hBlob.2.2.2).mpr ⟨body, rfl⟩
        rw [hflag0, show 9 * (wireWhisper :: body).length = 9 * 1 + 9 * body.length by simp [List.length_cons]; omega] at h123
        obtain ⟨_, hgF⟩ := det_seq_ex (o := oF) (la := 196) (lb := 64) h123
          (wireInnerOut_some_det (spec := spec) (M := M) ℓ Pt (wireWhisper :: body) body (wireInnerBytes_eval_whisper ℓ Pt body hdec)
            hbase dst (oF + 196) fp hp x 1 q0 m0 hw16 hbOut (by omega) hbh hfit hBlob (by simp [List.length_cons]; omega) (by simp))
          (t := wireInnerX (wireWhisper :: body).length) (by unfold wireInnerX; simp [List.length_cons]; omega)
        exact finish hgF
      · have hflag_nz : (9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5) ≠ 0 := by
          rw [hflag_eq]; exact fun hz => hWh ((whisper_flag_zero_iff hw16 m0 (x + 1) bs hBlob.2.2.2).mp hz)
        obtain ⟨_, hgF⟩ := det_seq_ex (o := oF) (la := 196) (lb := 64) h123
          (wireInnerOut_none_det (spec := spec) (M := M) ℓ Pt bs (wireInnerBytes_eval_none ℓ Pt bs hdec hWh) hbase dst
            (oF + 196) fp hp x 9 (9 * bs.length) ((9 - 9 * bs.length) + ((m0 (x + 1) &&& 511) ^^^ 5)) q0 m0 hw16 hbOut
            hflag_nz (by omega) (fits_mono hfit' (by omega)))
          (t := wireInnerX bs.length) (by unfold wireInnerX; omega)
        exact finish hgF
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 260 _ id (fun _ _ => False)).mono'
      (fun _ ⟨_, _, _, _, _, hP, hB⟩ => hValid ⟨hP, hB⟩) (fun _ _ _ h => h.elim) le_rfl⟩

end Det

/-! ## 3. Wide-field accounting, `GenOK`, and table -/

section Table

set_option linter.unusedSimpArgs false in
theorem sp_wireInnerLd {N dst : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) : SmallP N (wireInnerLd dst) := by
  simp only [wireInnerLd, SmallP, SmallF, true_and, and_true]; omega

set_option linter.unusedSimpArgs false in
theorem sp_wireInnerOut {N dst o : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : o + 64 ≤ N) : SmallP N (wireInnerOut dst o) := by
  smallp_auto

private theorem wideSum_wireInnerFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst ≤ N) (ho : oF + 260 ≤ N) : wideSum N (wireInnerFin w dst oF) ≤ 800 := by
  widesum_auto [wideSum_pkParse]

variable (ℓ : Nat) (Pt : Type)

@[expose] def codeWireInner (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => wireInnerFin w dst oF)

theorem gen_wireInner [BitCodec Pt] {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.wireInnerBytes))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeWireInner w ga la) (la + 260) (opReq ra)
      (fun ρ => Xa ρ + wireInnerX (a.eval ρ).length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wireInnerBytes a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeWireInner, codeUn, List.length_append, hlA, wireInnerFin_length],
    fun ρ => tA ρ + wireInnerX (a.eval ρ).length, fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeWireInner, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wireInnerBytes a) a
    offs dst room oP la 260 tA (fun ρ => wireInnerX (a.eval ρ).length) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := wireInnerFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (blk_r la hblk (hlA offs (dst + 1) oP))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ => ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def wireInnerBytesOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .wireInnerBytes where
  code := codeWireInner w; len := (· + 260); req := opReq; x v := wireInnerX v.length

@[expose] def atomicWireInnerTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .wireInnerBytes => some (wireInnerBytesOp ℓ Pt w)
  | _ => none

private theorem atomicWireInnerTbl_supp (w : Nat) :
    ∀ o io, atomicWireInnerTbl ℓ Pt w o = some io → ∃ h : o = .wireInnerBytes, h ▸ io = wireInnerBytesOp ℓ Pt w := by
  intro o io h; cases o <;> simp only [atomicWireInnerTbl, reduceCtorEq, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩

theorem atomicWireInnerTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicWireInnerTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicWireInnerTbl_supp ℓ Pt w) fun _ _ a ga la ra Xa hA => gen_wireInner ℓ Pt hw a ga la ra Xa hA

theorem atomicWireInnerTbl_covers_wireInnerBytes (w : Nat) :
    (atomicWireInnerTbl ℓ Pt w).Covers AtomicPureOp.wireInnerBytes := by simp [InlineTbl.Covers, atomicWireInnerTbl]

theorem atomicWireInnerTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .wireInnerBytes v ≤ s .wireInnerBytes v) :
    TblBnd (atomicWireInnerTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 260 N (fun _ => 800) :=
  singleTbl_bnd (atomicWireInnerTbl_supp ℓ Pt w)
    (fun v => by
      have hcost : (atomicPureOps ℓ Pt).cost .wireInnerBytes = 96 := rfl
      have hio : v.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .wireInnerBytes v := by
        show v.length / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _; omega
      have := hs v
      show wireInnerX v.length ≤ 1377 * (atomicPureOps ℓ Pt).cost .wireInnerBytes + 1377 * s .wireInnerBytes v
      unfold wireInnerX; rw [hcost]; omega)
    (fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega) (fun _ => le_rfl)
    (fun _ _ _ _ hA => by rw [Nat.add_comm]; exact genW_un hA (fun _ _ _ hd ho => ⟨wireInnerFin_length .., wideSum_wireInnerFin hN hwN (by omega) ho⟩) le_rfl)

end Table

end Computational.Proofs.WordRAM.Compile.InlineWireInner
