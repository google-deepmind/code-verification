/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.StandaloneWire  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for `InlineSpqrPreamble` (`spqrParsePreamble`)

Upgrades `atomicSpqrPreambleTbl_OK` to `atomicSpqrPreambleTbl_OKT` via `InlineOp.OKT.of_OK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrPreamble

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Expr AtomicPureOp atomicSig atomicPureOps)
open CryptoVerification.LibsignalSpqrV1 (MsgPreamble msgPreamble)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_cons execs_nil execs_append)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_loop det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode copyLoop)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len blob_facts)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisperFinOpt)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (vStep vIter vStep_bounds
  vIter_succ_right spqrExtra spqrPrologue verAndInit1 vfixA vfixB vbodyCode spqrVarLoop
  betweenPasses checkPass2 spqrParseNonEmpty emptyPrep spqrInvalidArm validHeadersA validHeadersB
  spqrValidTail spqrInnerIte spqrPreambleFin VarInv vbodyG vbody_det spqrVarLoop_det
  ProloguePost spqrPrologue_det ParsedMid emptyPrep_det verAndInit1_det betweenPasses_det
  sb_slice_of_blob spqrParseNonEmpty_det
  msgPreamble_rem_le spqrParsePreambleOp atomicSpqrPreambleTbl atomicSpqrPreambleTbl_OK)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  isSimpleAll BlockExitsTouched InlineOp.OKT InlineTbl.OKT instrsTouchedBelow_append
  execs_touchedBelow loopG_touchedBelow genTouched_un)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv (rdCode_tch
  copyLoop_postTouched blockPostTouched_of_det execs_data_queries_goto)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.StandaloneWire (whisperFinOpt_isSimpleAll
  whisperFinOpt_tch)

section Preamble

set_option linter.unusedSimpArgs false

private theorem vfixA_tch (B0 : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B0 vfixA c := by
  simp [vfixA, InstrsTouchedBelow, InstrTouchedBelow]

private theorem vfixB_tch (B0 : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B0 vfixB c := by
  simp [vfixB, InstrsTouchedBelow, InstrTouchedBelow]

/-- `BlockPostTouched` for `spqrVarLoop`, reusing `spqrVarLoop_det` + `vbody_det`. -/
theorem spqrVarLoop_postTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (oL fp hp a S0 : Nat) (sl : List (BitVec 8)) (m : Nat → Nat) (q0 act0 B0 : Nat)
    (hw : 64 ≤ w) (_hact0 : act0 ≤ 1)
    (hfa : Fits w (a + (S0 + 9 * sl.length) / w + 1))
    (hfS0 : Fits w (S0 + 9 * sl.length + 9))
    (hsb_sl : ∀ t (ht : t < 9 * sl.length + 1),
      sb w m a (S0 + t) = (BitCodec.encode sl)[t]'(by rw [enc_len]; exact ht))
    (haB : a + (S0 + 9 * sl.length) / w + 1 < B0)
    (hb : BlockAt p oL (spqrVarLoop oL)) :
    BlockPostTouched (spec := spec) w M p oL 55
      (VarInv w fp hp a S0 sl m q0 (0, 0, act0, 0) 10)
      (fun _ c' => VarInv w fp hp a S0 sl m q0 (vIter 10 0 sl (0, 0, act0, 0)) 0 c')
      (fun _ => B0) := by
  have hbr : p[oL]? = some (.branch (.eq xP xE) (oL + 53 + 2)) :=
    (hb.left (b₁ := [_]) (b₂ := vbodyCode ++ [.jump oL])).singleton
  have hj : p[oL + 1 + 53]? = some (.jump oL) := by
    have := hb.get (i := 1 + vbodyCode.length) (by simp [spqrVarLoop])
    rw [← Nat.add_assoc] at this
    simpa [spqrVarLoop, vbodyCode, rdCode, vfixA, vfixB] using this
  have hbody : BlockAt p (oL + 1) vbodyCode := by
    have h' : BlockAt p oL ([RAMInstr.branch (.eq xP xE) (oL + 55)] ++
        (vbodyCode ++ [.jump oL])) := by simpa [spqrVarLoop] using hb
    exact h'.right.left
  let stAt (k : Nat) : Nat × Nat × Nat × Nat := vIter (10 - k) 0 sl (0, 0, act0, 0)
  have hst_step : ∀ k, k + 1 ≤ 10 →
      stAt k = vStep (10 - (k + 1)) sl (stAt (k + 1)) := by
    intro k hk
    show vIter (10 - k) 0 sl (0, 0, act0, 0) = _
    rw [show 10 - k = (10 - (k + 1)) + 1 by omega, vIter_succ_right, Nat.zero_add]
  have hbodyDet : ∀ k, k + 1 ≤ 10 →
      DetB (spec := spec) w M p (oL + 1) 53
        (VarInv w fp hp a S0 sl m q0 (stAt (k + 1)) (k + 1)) vbodyG
        (fun _ c' => VarInv w fp hp a S0 sl m q0 (stAt k) k c') 53 := fun k hk => by
    rw [hst_step k hk]
    exact vbody_det (oL + 1) hbody fp hp a S0 sl m q0 (stAt (k + 1)) k hw hfa hfS0 hsb_sl
  have hLoopDet' := det_loop
    (spec := spec) (w := w) (M := M) (p := p) (.eq xP xE)
    (fun k c => VarInv w fp hp a S0 sl m q0 (stAt k) k c) (gB := vbodyG) hbr hj
    (fun k c pc' hI => by simpa [VarInv, goto] using hI)
    (fun c _ hI => by
      have hE := hI.2.2.2.2.2.2.2.2.2.2.2.1
      have hP := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [condHolds, hE, hP])
    (fun k c _ hI => by
      have hk := hI.1
      have hE := hI.2.2.2.2.2.2.2.2.2.2.2.1
      have hP := hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      simp [condHolds, hE, hP]; omega)
    (fun k => by
      by_cases hk : k + 1 ≤ 10
      · exact hbodyDet k hk
      · exact (det_vac
          (spec := spec) (w := w) (M := M) (p := p) (oL + 1) 53 53 vbodyG
          (fun _ _ => True)).mono' (fun _ hc => hk hc.1) (fun _ _ hc _ => (hk hc.1).elim) le_rfl)
    10
  refine blockPostTouched_of_det hLoopDet' fun c _ hc => ?_
  refine loopG_touchedBelow oL (oL + 53 + 2) vbodyG
    (fun k c₀ => VarInv w fp hp a S0 sl m q0 (stAt k) k c₀) B0
    (fun k c₀ pc' hI => by simpa [VarInv, goto] using hI) ?_ 10 c hc
  intro k c₀ hIk
  have hk10 : k + 1 ≤ 10 := hIk.1
  have hpc1 : (goto c₀ (oL + 1)).pc = oL + 1 := rfl
  have hIk1 : VarInv w fp hp a S0 sl m q0 (stAt (k + 1)) (k + 1) (goto c₀ (oL + 1)) := by
    simpa [VarInv, goto] using hIk
  have hpost := ((hbodyDet k hk10).post (goto c₀ (oL + 1)) ⟨hpc1, hIk1⟩
    (vbodyG (goto c₀ (oL + 1))) (by simp)).1.2.2
  have hvbody_eq : ∀ cc, vbodyG cc = execs vbodyCode cc := fun cc => by
    simp only [vbodyG, vbodyCode, execs_append]
  have hpost' : VarInv w fp hp a S0 sl m q0 (stAt k) k (vbodyG c₀) := by
    have hdq := execs_data_queries_goto vbodyCode c₀ (oL + 1)
    rw [← hvbody_eq, ← hvbody_eq] at hdq
    unfold VarInv at hpost ⊢
    rw [← hdq.1, ← hdq.2]
    exact hpost
  refine ⟨hpost', ?_⟩
  rw [hvbody_eq]
  apply execs_touchedBelow
  obtain ⟨_, _, hused, _, _, _, _, _, hW', _, hA', _, _, _, hS', _, _⟩ := hIk
  have ha_lt : c₀.data.regs xA + c₀.data.regs xS / c₀.data.regs xW + 1 < B0 := by
    rw [hA', hS', hW']
    have hdiv : (S0 + 9 * (stAt (k + 1)).2.1) / w ≤ (S0 + 9 * sl.length) / w :=
      Nat.div_le_div_right (by omega)
    omega
  obtain ⟨hR, -, -⟩ := rdCode_tch (B0 := B0) (c := c₀) ha_lt
  unfold vbodyCode
  simp only [instrsTouchedBelow_append, execs_append]
  exact ⟨hR, vfixA_tch B0 _, vfixB_tch B0 _⟩

/-- `BlockPostTouched` for `spqrParseNonEmpty`. -/
theorem spqrParseNonEmpty_postTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (oNE q0 fp hp hbase dst x B0 : Nat) (v : BitVec 8) (rest : List (BitVec 8))
    (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hfit : Fits w (hp + spqrExtra (v :: rest).length))
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode (v :: rest)))
    (hhpB : hp + 6 < B0)
    (hb : BlockAt p oNE (spqrParseNonEmpty oNE)) :
    BlockPostTouched (spec := spec) w M p oNE 145
      (ProloguePost w fp hp dst x m0 q0)
      (fun _ c' => ParsedMid w fp hp x (v :: rest) m0 q0 c')
      (fun _ => B0) := by
  -- Reuse `spqrParseNonEmpty_det` for the `ParsedMid` postcondition via `of_blockSpec`!
  obtain ⟨gNE, hNEDet⟩ := spqrParseNonEmpty_det (spec := spec) (w := w) (M := M) (p := p)
    oNE hb q0 fp hp hbase dst x v rest m0 hw hfit hBlob
  refine (BlockPostTouched.of_blockSpec hNEDet ?_).mono
    (fun _ _ h => h) (fun _ _ _ _ _ h => h.2) (fun _ _ _ => le_rfl)
  -- Now prove `BlockTouched` by sequencing the 5 sub-blocks of `spqrParseNonEmpty`!
  have hw0 : 0 < w := by omega
  obtain ⟨hLx, _, hxh⟩ := blob_facts hw0 hBlob
  have hfit' := hfit
  unfold spqrExtra at hfit'
  have hlen_vr : (v :: rest).length = rest.length + 1 := rfl
  rw [hlen_vr] at hLx hxh hfit'
  have hz_div := Nat.zero_le (9 * (rest.length + 1) / w)
  have hbV : BlockAt p oNE verAndInit1 := hb.left
  have hbL1 : BlockAt p (oNE + 13) (spqrVarLoop (oNE + 13)) := hb.right.left
  have hbBp : BlockAt p (oNE + 13 + 55) betweenPasses := hb.right.right.left
  have hbL2 : BlockAt p (oNE + 13 + 55 + 11) (spqrVarLoop (oNE + 79)) :=
    hb.right.right.right.left
  have hbC2 : BlockAt p (oNE + 13 + 55 + 11 + 55) checkPass2 := hb.right.right.right.right
  let m1 := Function.update m0 (hp + 1) v.toNat
  have hlow1 : ∀ a, a < hp → m1 a = m0 a := fun a ha => by
    dsimp only [m1]; rw [Function.update_of_ne (by omega)]
  have hVDet := verAndInit1_det (spec := spec) (M := M) oNE hbV q0 fp hp dst x v rest m0 hw hfit
    hBlob.2.2.2
  have hVPT : BlockPostTouched (spec := spec) w M p oNE 13
      (ProloguePost w fp hp dst x m0 q0)
      (fun _ c' => VarInv w fp hp (x + 1) 9 rest m1 q0 (0, 0, 1, 0) 10 c')
      (fun _ => B0) := by
    refine blockPostTouched_of_det hVDet fun c _ ⟨_, _, hhp, _, _, _, _, hA', _⟩ => ?_
    apply execs_touchedBelow
    have hx1B : x + 1 < B0 := by omega
    have hhp1B : hp + 1 < B0 := by omega
    unfold verAndInit1
    simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      u4, xA, xB, u5, u1, xD, xP, xS, xE, xF, regHp,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
      at hhp hA' hx1B hhp1B ⊢
    rw [hA', hhp]
    exact ⟨hx1B, hhp1B⟩
  have hfa1 : Fits w ((x + 1) + (9 + 9 * rest.length) / w + 1) := fits_mono hfit' (by
    rw [show 9 + 9 * rest.length = 9 * (rest.length + 1) by omega]; omega)
  have hfS1 : Fits w (9 + 9 * rest.length + 9) := fits_mono hfit' (by omega)
  have hsb1 := sb_slice_of_blob (m := m1) hw0 hBlob hlow1 (p0 := 1) (by simp)
  have hL1PT := spqrVarLoop_postTouched (spec := spec) (w := w) (M := M) (p := p)
    (oNE + 13) fp hp (x + 1) 9 rest m1 q0 1 B0 hw le_rfl hfa1 hfS1 hsb1
    (by rw [show 9 + 9 * rest.length = 9 * (rest.length + 1) by omega]; omega) hbL1
  let st1 := vIter 10 0 rest (0, 0, 1, 0)
  let ok_ep := st1.2.2.2 * (if st1.1 = 0 then 0 else 1)
  let S1 := 9 + 9 * st1.2.1
  let p1 := 1 + st1.2.1
  let sl2 := (v :: rest).drop p1
  let m2 := Function.update m1 (hp + 3) st1.1
  have hlow2 : ∀ a, a < hp → m2 a = m0 a := fun a ha => by
    dsimp only [m2]; rw [Function.update_of_ne (by omega)]; exact hlow1 a ha
  have hst1_bnds : st1.1 < 2 ^ 64 ∧ st1.2.1 ≤ rest.length ∧ st1.2.2.1 + st1.2.2.2 ≤ 1 := by
    suffices ∀ k i (s : Nat × Nat × Nat × Nat), i + k = 10 →
        s.1 < 2 ^ 64 → s.2.1 ≤ rest.length → s.2.2.1 + s.2.2.2 ≤ 1 →
        let r := vIter k i rest s
        r.1 < 2 ^ 64 ∧ r.2.1 ≤ rest.length ∧ r.2.2.1 + r.2.2.2 ≤ 1 from
      this 10 0 (0, 0, 1, 0) rfl (by norm_num) (Nat.zero_le _) (by decide)
    intro k
    induction k with
    | zero => intro _ _ _ h1 h2 h3; exact ⟨h1, h2, h3⟩
    | succ k ih =>
      intro i ⟨o0, u0, a0, k0⟩ hik h1 h2 h3
      dsimp only at h1 h2 h3
      have hb0 := vStep_bounds (i := i) (by omega) rest h1 h2 h3
      exact ih (i + 1) (vStep i rest (o0, u0, a0, k0)) (by omega) hb0.1 hb0.2.1 hb0.2.2
  have hBpDet := betweenPasses_det
    (spec := spec) (M := M) (oNE + 68) hbBp fp hp (x + 1) S1 sl2 m1 q0 st1 hw
    (fits_mono hfit' (by omega))
  have hBpPT : BlockPostTouched (spec := spec) w M p (oNE + 13 + 55) 11
      (VarInv w fp hp (x + 1) 9 rest m1 q0 st1 0)
      (fun _ c' => VarInv w fp hp (x + 1) S1 sl2 m2 q0 (0, 0, ok_ep, 0) 10 c')
      (fun _ => B0) := by
    refine (blockPostTouched_of_det hBpDet fun c _ ⟨_, _, _, _, _, hhp, _⟩ => ?_).mono
      (fun _ _ hI => ⟨hI.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1,
        hI.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.1,
        hI.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.1,
        hI.2.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      (fun _ _ _ _ _ h => h) (fun _ _ _ => le_rfl)
    apply execs_touchedBelow
    have hhp3B : hp + 3 < B0 := by omega
    unfold betweenPasses
    simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      u5, u1, xD, u2, xF, u3, xP, regHp,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
      at hhp hhp3B ⊢
    rwa [hhp]
  have hp1_le : p1 ≤ (v :: rest).length := by rw [hlen_vr]; omega
  have hS1_eq : S1 = 9 * p1 := by show 9 + 9 * st1.2.1 = 9 * (1 + st1.2.1); omega
  have hsl2_len : p1 + sl2.length = rest.length + 1 := by
    show p1 + ((v :: rest).drop p1).length = rest.length + 1
    rw [List.length_drop, hlen_vr]; omega
  have hfa2 : Fits w ((x + 1) + (S1 + 9 * sl2.length) / w + 1) := fits_mono hfit' (by
    rw [hS1_eq, show 9 * p1 + 9 * sl2.length = 9 * (rest.length + 1) by omega]; omega)
  have hfS2 : Fits w (S1 + 9 * sl2.length + 9) := fits_mono hfit' (by omega)
  have hsb2 : ∀ t (ht : t < 9 * sl2.length + 1),
      sb w m2 (x + 1) (S1 + t) = (BitCodec.encode sl2)[t]'(by rw [enc_len]; exact ht) := by
    rw [hS1_eq]; exact sb_slice_of_blob (m := m2) hw0 hBlob hlow2 hp1_le
  have hok_ep_le : ok_ep ≤ 1 := by
    have := hst1_bnds.2.2
    show st1.2.2.2 * (if st1.1 = 0 then 0 else 1) ≤ 1
    split <;> omega
  have hL2PT := spqrVarLoop_postTouched (spec := spec) (w := w) (M := M) (p := p)
    (oNE + 13 + 55 + 11) fp hp (x + 1) S1 sl2 m2 q0 ok_ep B0 hw hok_ep_le hfa2 hfS2 hsb2
    (by rw [hS1_eq, show 9 * p1 + 9 * sl2.length = 9 * (rest.length + 1) by omega]; omega) hbL2
  let st2 := vIter 10 0 sl2 (0, 0, ok_ep, 0)
  have hC2PT : BlockPostTouched (spec := spec) w M p (oNE + 13 + 55 + 11 + 55) 11
      (VarInv w fp hp (x + 1) S1 sl2 m2 q0 st2 0)
      (fun _ _ => True) (fun _ => B0) := by
    refine simple_blockPostTouched checkPass2 hbC2 rfl fun c _ hI _ => ⟨trivial, ?_⟩
    have hhp := hI.2.2.2.2.2.2.2.1
    have hhp5B : hp + 5 < B0 := by omega
    unfold checkPass2
    simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      u5, u1, xD, u4, u2, xF, u3, regHp,
      Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
      at hhp hhp5B ⊢
    rwa [hhp]
  have s12 := BlockPostTouched.seq hVPT hL1PT (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ h => h)
  have s123 := BlockPostTouched.seq s12 hBpPT (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ h => h)
  have s1234 := BlockPostTouched.seq s123 hL2PT (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ h => h)
  exact (BlockPostTouched.seq s1234 hC2PT (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).toBlockTouched

/-- `BlockPostTouched` for `spqrValidTail`. -/
theorem spqrValidTail_postTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (msg : List (BitVec 8)) (pr : MsgPreamble) (hok : msgPreamble msg = .ok pr)
    (dst oValid fp hp x q0 B0 : Nat) (m0 : Nat → Nat)
    (hw0 : 0 < w)
    (hLx : m0 x = 9 * msg.length + 1)
    (hx_lt : x < hp)
    (hdstB : fp + dst < B0)
    (hxp : x + 1 + wordsFor w (9 * msg.length + 1) ≤ hp)
    (hhpB : hp + 15 + 9 * msg.length < B0)
    (hb : BlockAt p oValid (spqrValidTail dst oValid)) :
    BlockPostTouched (spec := spec) w M p oValid 92
      (ParsedMid w fp hp x msg m0 q0)
      (fun _ _ => True)
      (fun _ => B0) := by
  have hbAB : BlockAt p oValid (validHeadersA ++ validHeadersB) := hb.left
  have hbLoop : BlockAt p (oValid + 44) (copyLoop (oValid + 44)) := hb.right.left
  have hbFin : BlockAt p (oValid + 44 + 38) (whisperFinOpt dst) := hb.right.right
  refine BlockPostTouched.param (fun c => c.data.regs xS) fun S => ?_
  by_cases hS_wit : ∃ p0, p0 ≤ msg.length ∧ msg.drop p0 = pr.remaining ∧ S = 9 * p0
  · obtain ⟨p0, hp0_le, hp0_drop, hS_eq⟩ := hS_wit
    have hrem_len : p0 + pr.remaining.length = msg.length := by
      rw [← hp0_drop, List.length_drop]; omega
    have hE_eq : (9 * msg.length + 1) - 1 = S + 9 * pr.remaining.length := by omega
    have hAB_simp : isSimpleAll (validHeadersA ++ validHeadersB) = true := rfl
    have hABPT : BlockPostTouched (spec := spec) w M p oValid 44
        (fun c => c.data.regs xS = S ∧ ParsedMid w fp hp x msg m0 q0 c)
        (fun _ c₁ => c₁.data.regs regFp = fp ∧ c₁.data.regs regHp = hp + 13 ∧
          (c₁.data.regs xW = w ∧ c₁.data.regs xA = x + 1 ∧ c₁.data.regs xD = hp + 14 ∧
            c₁.data.regs xE = S + 9 * pr.remaining.length ∧ c₁.data.regs xS = S ∧
            c₁.data.regs xP = 0))
        (fun _ => B0) := by
      refine simple_blockPostTouched (validHeadersA ++ validHeadersB) hbAB hAB_simp ?_
      rintro c _ ⟨hS_c, _, hfp, hhp, hW', _, _, hA', _, hlow, _⟩ _
      have hmx_c : c.data.mem x = 9 * msg.length + 1 := by rw [hlow x hx_lt, hLx]
      have hx_sub : x + 1 - 1 = x := by omega
      have hmx_afterA : (execs validHeadersA c).data.mem x = 9 * msg.length + 1 := by
        simp +decide only [validHeadersA, execs_cons, execs_nil, exec,
          _root_.MainSecurity.RAMData.set, _root_.MainSecurity.RAMBinOp.eval,
          Function.update_apply, hhp]
        simp [show x ≠ hp + 8 by omega, show x ≠ hp + 7 by omega, show x ≠ hp + 6 by omega,
          show x ≠ hp + 4 by omega, show x ≠ hp + 2 by omega, show x ≠ hp by omega, hmx_c]
      refine ⟨?_, ?_⟩
      · rw [execs_append]
        have hfpA : (execs validHeadersA c).data.regs regFp = fp := by
          simp +decide [validHeadersA, exec, hfp]
        have hhpA : (execs validHeadersA c).data.regs regHp = hp := by
          simp +decide [validHeadersA, exec, hhp]
        have hWA : (execs validHeadersA c).data.regs xW = w := by
          simp +decide [validHeadersA, exec, hW']
        have hAA : (execs validHeadersA c).data.regs xA = x + 1 := by
          simp +decide [validHeadersA, exec, hA']
        have hSA : (execs validHeadersA c).data.regs xS = S := by
          simp +decide [validHeadersA, exec, hS_c]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp +decide [validHeadersB, exec, hfpA]
        · simp +decide [validHeadersB, exec, _root_.MainSecurity.RAMBinOp.eval, hhpA]
        · simp +decide [validHeadersB, exec, hWA]
        · simp +decide [validHeadersB, exec, hAA]
        · simp +decide [validHeadersB, exec, _root_.MainSecurity.RAMBinOp.eval, hhpA]
        · simp +decide [validHeadersB, exec, _root_.MainSecurity.RAMBinOp.eval, hhpA, hAA,
            hx_sub, show x ≠ hp + 12 by omega, show x ≠ hp + 11 by omega,
            show x ≠ hp + 10 by omega, show x ≠ hp + 9 by omega, hmx_afterA]
          exact hE_eq
        · simp +decide [validHeadersB, exec, hSA]
        · simp +decide [validHeadersB, exec]
      · simp only [instrsTouchedBelow_append, execs_append]
        refine ⟨?_, ?_⟩
        · have h0 : hp < B0 := by omega
          have h2 : hp + 2 < B0 := by omega
          have h4 : hp + 4 < B0 := by omega
          have h6 : hp + 6 < B0 := by omega
          have h7 : hp + 7 < B0 := by omega
          have h8 : hp + 2 * 4 < B0 := by omega
          unfold validHeadersA
          simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
            _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
            u1, u2, u3, u4, u5, regHp,
            Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
            at hhp h0 h2 h4 h6 h7 h8 ⊢
          rw [hhp]
          exact ⟨h0, h2, h4, h6, h7, by omega⟩
        · have hhpA : (execs validHeadersA c).data.regs regHp = hp := by
            simp +decide [validHeadersA, exec, hhp]
          have hAA : (execs validHeadersA c).data.regs xA = x + 1 := by
            simp +decide [validHeadersA, exec, hA']
          have h9 : hp + 9 < B0 := by omega
          have h10 : hp + 10 < B0 := by omega
          have h11 : hp + 11 < B0 := by omega
          have h12 : hp + 12 < B0 := by omega
          have hxB : x < B0 := by omega
          have h13 : hp + 12 + 1 < B0 := by omega
          have h14 : hp + 12 + 1 + 1 < B0 := by omega
          unfold validHeadersB
          simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
            _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
            u1, u2, u3, u4, u5, xF, xA, xS, xE, xD, xP, regHp,
            Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
            at hhpA hAA h9 h10 h11 h12 hxB h13 h14 ⊢
          rw [hhpA, hAA, hx_sub]
          exact ⟨h9, h10, h11, h12, hxB, h13, h14⟩
    have haB : ∀ j < pr.remaining.length, x + 1 + (S + 9 * j) / w + 1 < B0 := fun j hj => by
      have := div_lt_wordsFor hw0 (show S + 9 * j < 9 * msg.length + 1 by omega)
      omega
    have hdB : ∀ j < pr.remaining.length, hp + 14 + (0 + 9 * j) / w + 1 < B0 := fun j hj => by
      have := Nat.div_le_self (0 + 9 * j) w
      omega
    have hLoopPT : BlockPostTouched (spec := spec) w M p (oValid + 44) 38
        (fun c₁ => c₁.data.regs regFp = fp ∧ c₁.data.regs regHp = hp + 13 ∧
          (c₁.data.regs xW = w ∧ c₁.data.regs xA = x + 1 ∧ c₁.data.regs xD = hp + 14 ∧
            c₁.data.regs xE = S + 9 * pr.remaining.length ∧ c₁.data.regs xS = S ∧
            c₁.data.regs xP = 0))
        (fun _ c₂ => c₂.data.regs regFp = fp ∧ c₂.data.regs regHp = hp + 13)
        (fun _ => B0) := by
      refine (copyLoop_postTouched (oValid + 44) (x + 1) (hp + 14) S 0 pr.remaining.length B0
        haB hdB hbLoop).mono
        (fun _ _ h => h.2.2)
        (fun c₁ c₂ _ ⟨hfp₁, hhp₁, _⟩ _ ⟨_, _, hkeep⟩ =>
          ⟨by rw [hkeep regFp (by decide) (by decide) (by decide), hfp₁],
           by rw [hkeep regHp (by decide) (by decide) (by decide), hhp₁]⟩)
        (fun _ _ _ => le_rfl)
    have hFinPT : BlockPostTouched (spec := spec) w M p (oValid + 44 + 38) 10
        (fun c₂ => c₂.data.regs regFp = fp ∧ c₂.data.regs regHp = hp + 13)
        (fun _ _ => True) (fun _ => B0) :=
      simple_blockPostTouched (whisperFinOpt dst) hbFin (whisperFinOpt_isSimpleAll dst)
        fun c₂ _ ⟨hfp₂, hhp₂⟩ _ =>
          ⟨trivial, whisperFinOpt_tch (by rw [hhp₂]; omega) (by rw [hfp₂]; exact hdstB)⟩
    have s12 := BlockPostTouched.seq hABPT hLoopPT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ h => h)
    exact BlockPostTouched.seq s12 hFinPT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)
  · refine BlockPostTouched.vacuous fun c _ ⟨hS_c, hc⟩ => hS_wit ?_
    have hpm := hc.2.2.2.2.2.2.2.2.2
    rw [hok] at hpm
    obtain ⟨_, p0, hp0_le, hp0_drop, hS_eq, _⟩ := hpm
    exact ⟨p0, hp0_le, hp0_drop, by rw [← hS_c, hS_eq]⟩

theorem spqrPreambleFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (msg : List (BitVec 8)) (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (spqrPreambleFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 274
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + spqrExtra msg.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode msg))
      (fun c => c.data.regs regHp + spqrExtra msg.length) := by
  have hw0 : 0 < w := by omega
  have h1 : BlockAt p oF (spqrPrologue w dst ++
      ([RAMInstr.branch (.eq u2 u3) (oF + 163)] ++
        (spqrParseNonEmpty (oF + 17) ++ ([RAMInstr.jump (oF + 176)] ++ emptyPrep)))) := hblk.left
  have h2 : BlockAt p (oF + 176) ([RAMInstr.branch (.eq u3 u4) (oF + 176 + 6)] ++
      (spqrInvalidArm dst ++
        ([RAMInstr.jump (oF + 176 + 98)] ++ spqrValidTail dst (oF + 176 + 6)))) := by
    simpa [spqrInnerIte] using hblk.right
  have hbPro : BlockAt p oF (spqrPrologue w dst) := h1.left
  have hBr1 : p[oF + 16]? = some (.branch (.eq u2 u3) (oF + 16 + 145 + 2)) :=
    h1.right.left.singleton
  have hbNE : BlockAt p (oF + 16 + 1) (spqrParseNonEmpty (oF + 17)) := h1.right.right.left
  have hJmp1 : p[oF + 16 + 1 + 145]? = some (.jump (oF + 16 + (145 + 2 + 13))) :=
    h1.right.right.right.left.singleton
  have hbEmp : BlockAt p (oF + 16 + 145 + 2) emptyPrep := h1.right.right.right.right
  have hBr2 : p[oF + 176]? = some (.branch (.eq u3 u4) (oF + 176 + 4 + 2)) :=
    h2.left.singleton
  have hbInv : BlockAt p (oF + 176 + 1) (spqrInvalidArm dst) := h2.right.left
  have hJmp2 : p[oF + 176 + 1 + 4]? = some (.jump (oF + 176 + (4 + 2 + 92))) :=
    h2.right.right.left.singleton
  have hbVal : BlockAt p (oF + 176 + 4 + 2) (spqrValidTail dst (oF + 176 + 6)) :=
    h2.right.right.right
  refine (BlockPostTouched.param (Post := fun _ _ => True)
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem)) ?_).toBlockExitsTouched
  rintro ⟨q0, fp, hp, x, m0⟩
  set B0 := hp + spqrExtra msg.length
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧
      Fits w (hp + spqrExtra msg.length)) ∧ BlobAt w m0 hbase hp x (BitCodec.encode msg)
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩ := hValid
    obtain ⟨hLx, hbx, hxh⟩ := blob_facts hw0 hBlob
    have hB0_eq : B0 = hp + (38 * msg.length + 1350) := rfl
    have hxp : x + 1 + wordsFor w (9 * msg.length + 1) ≤ hp := by
      have hl : (BitCodec.encode msg).length = 9 * msg.length + 1 := enc_len msg
      have := hBlob.2.2.1
      rwa [hl] at this
    have hw1 : 1 ≤ wordsFor w (9 * msg.length + 1) := by
      unfold wordsFor
      simp only [show w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_pos (by omega) hw0
    have hProDet := spqrPrologue_det (spec := spec) (M := M) dst oF hbPro q0 fp hp x
      (spqrExtra msg.length) m0 hw hfit (by omega) (by omega)
    have hProPT : BlockPostTouched (spec := spec) w M p oF 16
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
          c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
        (fun _ c₁ => ProloguePost w fp hp dst x m0 q0 c₁)
        (fun _ => B0) := by
      refine blockPostTouched_of_det hProDet fun c _ ⟨_, hfp, _, hm, hx0⟩ => ?_
      apply execs_touchedBelow
      have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
      have hd1B : fp + (dst + 1) < B0 := by omega
      have hxB : x < B0 := by omega
      unfold spqrPrologue
      simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
        _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
        u5, u1, xA, u2, xW, xMask, u3, xB, regFp,
        Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
        at hfp hm hx0 hd1B hxB ⊢
      rw [hfp, hfpd1, hm, hx0]
      exact ⟨hd1B, hxB⟩
    have hPhase1PT : BlockPostTouched (spec := spec) w M p oF 176
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
          c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
        (fun _ c' => ParsedMid w fp hp x msg m0 q0 c')
        (fun _ => B0) := by
      cases msg with
      | nil =>
        have hm1 : m0 x = 1 := by simpa using hLx
        have hEmpDet := emptyPrep_det (spec := spec) (M := M) (oF + 16 + 145 + 2) hbEmp q0 fp hp
          dst x m0 hw hfit
        have hEmpPT : BlockPostTouched (spec := spec) w M p (oF + 16 + 145 + 2) 13
            (ProloguePost w fp hp dst x m0 q0)
            (fun _ c' => ParsedMid w fp hp x [] m0 q0 c')
            (fun _ => B0) := by
          refine blockPostTouched_of_det hEmpDet fun c _ ⟨_, _, hhp, _⟩ => ?_
          apply execs_touchedBelow
          have h1' : hp + 1 < B0 := by omega
          have h3' : hp + 3 < B0 := by omega
          have h5' : hp + 5 < B0 := by omega
          unfold emptyPrep
          simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
            _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
            u4, u5, u1, xS, u3, regHp,
            Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
            at hhp h1' h3' h5' ⊢
          rw [hhp]
          exact ⟨h1', h3', h5'⟩
        have hNEVac : BlockPostTouched (spec := spec) w M p (oF + 16 + 1) 145
            (fun _ => False) (fun _ _ => True) (fun _ => B0) :=
          BlockPostTouched.vacuous fun _ _ h => h
        have hIte1 := BlockPostTouched.ite (Pre := ProloguePost w fp hp dst x m0 q0)
          (Post := fun _ c' => ParsedMid w fp hp x [] m0 q0 c')
          (.eq u2 u3) hBr1 hJmp1 hEmpPT hNEVac
          (fun c _ hc _ => ⟨by simpa [ProloguePost, goto] using hc, le_rfl, fun _ h => h⟩)
          (fun c _ hc hcond => by
            have hu2 := hc.2.2.2.2.2.2.2.2.2.1
            have hu3 := hc.2.2.2.2.2.2.2.2.2.2
            simp [condHolds, hu2, hu3, hm1] at hcond)
        exact BlockPostTouched.seq hProPT hIte1 (fun _ _ _ => le_rfl)
          (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ h => h)
      | cons v rest =>
        have hm_ne1 : m0 x ≠ 1 := by simp at hLx; omega
        have hNEPT := spqrParseNonEmpty_postTouched (spec := spec) (w := w) (M := M) (p := p)
          (oF + 17) q0 fp hp hbase dst x B0 v rest m0 hw hfit hBlob (by omega) hbNE
        have hEmpVac : BlockPostTouched (spec := spec) w M p (oF + 16 + 145 + 2) 13
            (fun _ => False) (fun _ _ => True) (fun _ => B0) :=
          BlockPostTouched.vacuous fun _ _ h => h
        have hIte1 := BlockPostTouched.ite (Pre := ProloguePost w fp hp dst x m0 q0)
          (Post := fun _ c' => ParsedMid w fp hp x (v :: rest) m0 q0 c')
          (.eq u2 u3) hBr1 hJmp1 hEmpVac hNEPT
          (fun c _ hc hcond => by
            have hu2 := hc.2.2.2.2.2.2.2.2.2.1
            have hu3 := hc.2.2.2.2.2.2.2.2.2.2
            simp only [condHolds, hu2, hu3, decide_eq_true_eq] at hcond
            exact (hm_ne1 hcond).elim)
          (fun c _ hc _ =>
            ⟨by simpa [ProloguePost, goto] using hc, le_rfl,
             fun _ h => by simpa [ParsedMid, goto] using h⟩)
        exact BlockPostTouched.seq hProPT hIte1 (fun _ _ _ => le_rfl)
          (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ h => h)
    have hInvPT : BlockPostTouched (spec := spec) w M p (oF + 176 + 1) 4
        (fun c => c.data.regs regFp = fp) (fun _ _ => True) (fun _ => B0) := by
      refine simple_blockPostTouched (spqrInvalidArm dst) hbInv rfl fun c _ hfp' _ => ⟨trivial, ?_⟩
      have hd0B : fp + dst < B0 := by omega
      unfold spqrInvalidArm
      simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
        _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
        u1, u2, regFp, Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true]
        at hfp' hd0B ⊢
      rwa [hfp']
    have hPhase2PT : BlockPostTouched (spec := spec) w M p (oF + 176) 98
        (ParsedMid w fp hp x msg m0 q0) (fun _ _ => True) (fun _ => B0) := by
      cases hpm : msgPreamble msg with
      | ok pr =>
        have hValPT := spqrValidTail_postTouched (spec := spec) (w := w) (M := M) (p := p)
          msg pr hpm dst (oF + 176 + 6) fp hp x q0 B0 m0 hw0 hLx (by omega) (by omega) hxp
          (by omega) hbVal
        exact BlockPostTouched.ite (Pre := ParsedMid w fp hp x msg m0 q0) (Post := fun _ _ => True)
          (.eq u3 u4) hBr2 hJmp2 hValPT hInvPT
          (fun c _ hc _ => ⟨by simpa [ParsedMid, goto] using hc, le_rfl, fun _ _ => trivial⟩)
          (fun c _ hc _ => ⟨by simp [goto, hc.2.1], le_rfl, fun _ _ => trivial⟩)
      | error _ =>
        have hValVac : BlockPostTouched (spec := spec) w M p (oF + 176 + 4 + 2) 92
            (fun _ => False) (fun _ _ => True) (fun _ => B0) :=
          BlockPostTouched.vacuous fun _ _ h => h
        exact BlockPostTouched.ite (Pre := ParsedMid w fp hp x msg m0 q0) (Post := fun _ _ => True)
          (.eq u3 u4) hBr2 hJmp2 hValVac hInvPT
          (fun c _ hc hcond => by
            have hpm' := hc.2.2.2.2.2.2.2.2.2
            rw [hpm] at hpm'
            simp [condHolds, hpm', hc.2.2.2.2.2.2.2.1] at hcond)
          (fun c _ hc _ => ⟨by simp [goto, hc.2.1], le_rfl, fun _ _ => trivial⟩)
    exact (BlockPostTouched.seq hPhase1PT hPhase2PT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h => ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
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

theorem spqrParsePreambleOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrParsePreambleOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicSpqrPreambleTbl_OK ℓ Pt w B hw .spqrParsePreamble _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => spqrPreambleFin w dst oF) 274
    (fun ρ => spqrExtra (a.eval ρ).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, spqrParsePreambleOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (spqrPreambleFin_exitsTouched (a.eval ρ) hb dst room (oP + la) hroom hw hblk).mono
    (fun c _ ⟨hP, _, hr⟩ => by
      obtain ⟨_, _, hb0, hw', hbh, hfit, _⟩ := hP
      exact ⟨⟨hw', hb0, hbh, hfit⟩, hr.2.2⟩)
    (fun _ _ _ => le_rfl)

theorem atomicSpqrPreambleTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrPreambleTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSpqrPreambleTbl, reduceCtorEq, Option.some.injEq] at h
  case spqrParsePreamble =>
    subst h
    exact spqrParsePreambleOp_OKT ℓ Pt w B hw

end Preamble

end Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrPreamble
