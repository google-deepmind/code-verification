/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlinePlainOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for standalone wire & plaintext inline tables

Upgrades `InlineSplitWhisperOps` (`atomicSplitWhisperTbl_OKT`) and `InlinePlainOps`
(`atomicPlainTbl_OKT`) to `InlineTbl.OKT` via `InlineOp.OKT.of_OK`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.StandaloneWire

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Expr AtomicPureOp atomicSig atomicPureOps)
open _root_.CryptoVerification.E2E (wireWhisper)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 copyLoop)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (SegSt)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF_length closeCode
  div_lt_wordsFor)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dB encode_bytes_dB
  deconvLoop DeconvInv)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (whisper_flag_zero_iff
  whisperCheckCode whisperValidSetup whisperFinOpt whisperValidArm splitWhisperFin
  WhisperCheckPost whisperCheck_det whisperSetup_det splitWhisperWireOp
  atomicSplitWhisperTbl atomicSplitWhisperTbl_OK)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (plainToBytesSpec fitPlainSpec
  plainDefaultExtra zeroBodyCode zeroLoop plainDefaultSetup plainDefaultFin wordsFor_eight_le
  btpExtra btpLen btpNoneFin btpCheckCode btpValidSetup btpValidArm btpSomeFin btpFin
  btpM1 btpRs BtpCheckPost btpCheck_det btpSetup_det
  plainDefaultOp plainToBytesOp fitPlainOp bytesToPlainOp atomicPlainTbl atomicPlainTbl_OK)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  isSimpleAll BlockExitsTouched InlineOp.OKT InlineTbl.OKT execs_touchedBelow genTouched_un
  framePre_win_lt_hb)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv (closeCode_isSimpleAll
  closeCode_tch copyLoop_postTouched blockPostTouched_of_det deconvLoop_postTouched_of_blob
  convOp_OKT deconvOp_OKT)

/-! ## 1. `InlineSplitWhisperOps` (`whisperFinOpt_tch`, `atomicSplitWhisperTbl_OKT`) -/

section SplitWhisper

set_option linter.unusedSimpArgs false

theorem whisperFinOpt_isSimpleAll (dst : Nat) : isSimpleAll (whisperFinOpt dst) = true := rfl

theorem whisperFinOpt_tch {B0 dst : Nat} {c : RAMCfg numRegs}
    (hhp : c.data.regs regHp < B0) (hdst : c.data.regs regFp + dst < B0) :
    InstrsTouchedBelow B0 (whisperFinOpt dst) c := by
  unfold whisperFinOpt
  simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
    _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
    u1, u2, u3, xW, xF, regFp, regHp,
    Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
    at hhp hdst ⊢
  exact ⟨hhp, hdst⟩

theorem splitWhisperFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (bs : List (BitVec 8)) (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (splitWhisperFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 83
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + bx bs.length)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + bx bs.length) := by
  have h' : BlockAt p oF (whisperCheckCode dst ++
      ([RAMInstr.branch (.eq u3 u4) (oF + 19)] ++
        ([RAMInstr.store u1 u4] ++
          ([RAMInstr.jump (oF + 83)] ++ whisperValidArm w dst oF)))) := hblk
  have hChk : BlockAt p oF (whisperCheckCode dst) := h'.left
  have hBr : p[oF + 16]? = some (.branch (.eq u3 u4) (oF + 16 + 1 + 2)) :=
    h'.right.left.singleton
  have hInv : BlockAt p (oF + 16 + 1) [.store u1 u4] := h'.right.right.left
  have hJmp : p[oF + 16 + 1 + 1]? = some (.jump (oF + 16 + (1 + 2 + 64))) :=
    h'.right.right.right.left.singleton
  have hArm : BlockAt p (oF + 19)
      (whisperValidSetup w ++ (copyLoop (oF + 35) ++ whisperFinOpt dst)) :=
    h'.right.right.right.right
  have hSet : BlockAt p (oF + 19) (whisperValidSetup w) := hArm.left
  have hLoop : BlockAt p (oF + 35) (copyLoop (oF + 35)) := hArm.right.left
  have hFin : BlockAt p (oF + 35 + 38) (whisperFinOpt dst) := hArm.right.right
  have hw0 : 0 < w := by omega
  refine (BlockPostTouched.param (Post := fun _ _ => True)
    (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
      c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem)) ?_).toBlockExitsTouched
  rintro ⟨q0, fp, hp, x, m0⟩
  set B0 := hp + bx bs.length
  by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧
      Fits w (hp + bx bs.length)) ∧ BlobAt w m0 hbase hp x (BitCodec.encode bs)
  · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hmx, hbx, hxp, hunp⟩ := hValid
    have hB0_eq : B0 = hp + (38 * bs.length + 66) := rfl
    have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
      rw [encode_bytes_dB, frameF_length]
    have hw1 : 1 ≤ wordsFor w (BitCodec.encode bs).length := by
      unfold wordsFor
      simp only [show w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_pos (by omega) hw0
    have hChkDet := whisperCheck_det (spec := spec) (M := M) dst oF hChk q0 fp hp x (bx bs.length)
      m0 hw hfit (by omega) (by omega)
    have hChkPT : BlockPostTouched (spec := spec) w M p oF 16
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
          c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
        (fun _ c₁ => WhisperCheckPost fp hp dst x m0 q0 c₁)
        (fun _ => B0) := by
      refine blockPostTouched_of_det hChkDet fun c _ ⟨_, hfp, _, hm, hx0⟩ => ?_
      apply execs_touchedBelow
      have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
      have hd1B : fp + (dst + 1) < B0 := by omega
      have hxB : x < B0 := by omega
      have hx1B : x + 1 < B0 := by omega
      unfold whisperCheckCode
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
    by_cases hOk : ∃ body, bs = wireWhisper :: body
    · obtain ⟨body, rfl⟩ := hOk
      have hflag0 : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) = 0 := by
        rw [hmx]
        exact (whisper_flag_zero_iff hw m0 (x + 1) (wireWhisper :: body) hunp).mpr ⟨body, rfl⟩
      have hl_body : (BitCodec.encode (wireWhisper :: body)).length = 9 * (body.length + 1) + 1 :=
        hl
      have hfLx : Fits w (BitCodec.encode (wireWhisper :: body)).length := by
        rw [hl_body]
        exact fits_mono hfit (by simp [bx]; omega)
      have hSetDet := whisperSetup_det (spec := spec) (M := M) (oF + 19) hSet q0 fp hp dst x
        (BitCodec.encode (wireWhisper :: body)).length m0 hw hmx hfLx
        (fits_mono hfit (by simp only [bx]; omega))
      have hSetPT : BlockPostTouched (spec := spec) w M p (oF + 19) 16
          (WhisperCheckPost fp hp dst x m0 q0)
          (fun _ c₁ => c₁.data.regs regFp = fp ∧ c₁.data.regs regHp = hp + 1 ∧
            (c₁.data.regs xW = w ∧ c₁.data.regs xA = x + 1 ∧ c₁.data.regs xD = hp + 2 ∧
              c₁.data.regs xE = 9 + 9 * body.length ∧ c₁.data.regs xS = 9 ∧ c₁.data.regs xP = 0))
          (fun _ => B0) := by
        refine (blockPostTouched_of_det hSetDet fun c _ ⟨_, _, hhp, _⟩ => ?_).mono
          (fun _ _ h => h)
          (fun _ c₁ _ _ _ ⟨hSeg, hA', hS', hE', _⟩ => by
            obtain ⟨_, hfp₁, hhp₁, hW₁, _, _, hD₁, hP₁, _⟩ := hSeg
            exact ⟨hfp₁, hhp₁, hW₁, hA', by omega, by rw [hE', hl_body]; omega, hS', hP₁⟩)
          (fun _ _ _ => le_rfl)
        apply execs_touchedBelow
        have hhpB : hp < B0 := by simp only [B0, bx]; omega
        have hhp1B : hp + 1 < B0 := by simp only [B0, bx]; omega
        have hhp2B : hp + 1 + 1 < B0 := by simp only [B0, bx]; omega
        unfold whisperValidSetup
        simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
          _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
          u2, u3, u5, xF, xE, xS, xD, xP, xW, xMask, regHp,
          Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
          at hhp hhpB hhp1B hhp2B ⊢
        rw [hhp]
        exact ⟨hhpB, hhp1B, hhp2B⟩
      have haB : ∀ j < body.length, x + 1 + (9 + 9 * j) / w + 1 < B0 := fun j hj => by
        have := div_lt_wordsFor hw0
          (show 9 + 9 * j < (BitCodec.encode (wireWhisper :: body)).length by rw [hl_body]; omega)
        simp only [B0, bx, List.length_cons] at hB0_eq ⊢
        omega
      have hdB : ∀ j < body.length, hp + 2 + (0 + 9 * j) / w + 1 < B0 := fun j hj => by
        have := Nat.div_le_self (0 + 9 * j) w
        simp only [B0, bx, List.length_cons] at ⊢
        omega
      have hLoopPT : BlockPostTouched (spec := spec) w M p (oF + 35) 38
          (fun c₁ => c₁.data.regs regFp = fp ∧ c₁.data.regs regHp = hp + 1 ∧
            (c₁.data.regs xW = w ∧ c₁.data.regs xA = x + 1 ∧ c₁.data.regs xD = hp + 2 ∧
              c₁.data.regs xE = 9 + 9 * body.length ∧ c₁.data.regs xS = 9 ∧ c₁.data.regs xP = 0))
          (fun _ c₂ => c₂.data.regs regFp = fp ∧ c₂.data.regs regHp = hp + 1)
          (fun _ => B0) := by
        refine (copyLoop_postTouched (oF + 35) (x + 1) (hp + 2) 9 0 body.length B0 haB hdB
          hLoop).mono
          (fun _ _ h => h.2.2)
          (fun c₁ c₂ _ ⟨hfp₁, hhp₁, _⟩ _ ⟨_, _, hkeep⟩ =>
            ⟨by rw [hkeep regFp (by decide) (by decide) (by decide), hfp₁],
             by rw [hkeep regHp (by decide) (by decide) (by decide), hhp₁]⟩)
          (fun _ _ _ => le_rfl)
      have hFinPT : BlockPostTouched (spec := spec) w M p (oF + 35 + 38) 10
          (fun c₂ => c₂.data.regs regFp = fp ∧ c₂.data.regs regHp = hp + 1)
          (fun _ _ => True) (fun _ => B0) :=
        simple_blockPostTouched (whisperFinOpt dst) hFin (whisperFinOpt_isSimpleAll dst)
          fun c₂ _ ⟨hfp₂, hhp₂⟩ _ =>
            ⟨trivial, whisperFinOpt_tch
              (by rw [hhp₂]; simp only [B0, bx]; omega)
              (by rw [hfp₂]; simp only [B0, bx]; omega)⟩
      have hA1 := BlockPostTouched.seq hSetPT hLoopPT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ h2 => h2)
      have hArmPT := BlockPostTouched.seq hA1 hFinPT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ h2 => ⟨h2, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)
      have hItePT := BlockPostTouched.ite (Pre := WhisperCheckPost fp hp dst x m0 q0)
        (Post := fun _ _ => True) (.eq u3 u4) hBr hJmp hArmPT hElsePT
        (fun c _ hc _ => ⟨by simpa [WhisperCheckPost, goto] using hc, le_rfl, fun _ _ => trivial⟩)
        (fun c _ hc _ => ⟨by simp [goto, hc.2.2.2.2.1]; simp [B0, bx]; omega, le_rfl,
          fun _ _ => trivial⟩)
      exact (BlockPostTouched.seq hChkPT hItePT (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
        (fun c _ ⟨heq, _⟩ => by
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hq, hfp, hhp, hx_eq, hm⟩ := heq
          rw [hfp, hm] at hx_eq
          exact ⟨hq, hfp, hhp, hm, hx_eq⟩)
        (fun _ _ _ _ _ _ => trivial)
        (fun c _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; rw [heq.2.2.1])
    · have hflag_nz : (10 - m0 x) + ((m0 (x + 1) &&& 511) ^^^ 5) ≠ 0 := by
        rw [hmx]
        intro hz
        exact hOk ((whisper_flag_zero_iff hw m0 (x + 1) bs hunp).mp hz)
      have hArmVac : BlockPostTouched (spec := spec) w M p (oF + 16 + 1 + 2) 64
          (fun _ => False) (fun _ _ => True) (fun _ => B0) :=
        BlockPostTouched.vacuous fun _ _ h => h
      have hItePT := BlockPostTouched.ite (Pre := WhisperCheckPost fp hp dst x m0 q0)
        (Post := fun _ _ => True) (.eq u3 u4) hBr hJmp hArmVac hElsePT
        (fun c _ hc hcond => by
          obtain ⟨_, _, _, _, _, _, _, _, hu4, hu3⟩ := hc
          simp only [condHolds, hu3, hu4, decide_eq_true_eq] at hcond
          exact (hflag_nz hcond).elim)
        (fun c _ hc _ => ⟨by simp [goto, hc.2.2.2.2.1]; simp [B0, bx]; omega, le_rfl,
          fun _ _ => trivial⟩)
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

theorem splitWhisperWireOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (splitWhisperWireOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicSplitWhisperTbl_OK ℓ Pt w B hw .splitWhisperWire _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => splitWhisperFin w dst oF) 83
    (fun ρ => bx (a.eval ρ).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, splitWhisperWireOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (splitWhisperFin_exitsTouched (a.eval ρ) hb dst room (oP + la) hroom hw hblk).mono
    (fun c _ ⟨hP, _, hr⟩ => by
      obtain ⟨_, _, hb0, hw', hbh, hfit, _⟩ := hP
      exact ⟨⟨hw', hb0, hbh, hfit⟩, hr.2.2⟩)
    (fun _ _ _ => le_rfl)

theorem atomicSplitWhisperTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSplitWhisperTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSplitWhisperTbl, reduceCtorEq, Option.some.injEq] at h
  case splitWhisperWire =>
    subst h
    exact splitWhisperWireOp_OKT ℓ Pt w B hw

end SplitWhisper

/-! ## 2. `InlinePlainOps` (`atomicPlainTbl_OKT`) -/

section PlainOps

set_option linter.unusedSimpArgs false

private def zeroTchInv (fp hp W : Nat) (c : RAMCfg numRegs) : Prop :=
  ∃ j ≤ W,
    c.data.regs regFp = fp ∧
    c.data.regs regHp = hp + (W + 1) ∧
    c.data.regs xB = 1 ∧
    c.data.regs xD = hp + 1 + j

theorem plainDefaultFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (ℓ hbase dst oF : Nat) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (plainDefaultFin w ℓ dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 15
      (fun c => c.data.regs regFp + dst < hbase ∧ hbase ≤ c.data.regs regHp)
      (fun c => c.data.regs regHp + plainDefaultExtra ℓ) := by
  have h' : BlockAt p oF (plainDefaultSetup w ℓ ++ (zeroLoop (oF + 8) ++ closeCode dst)) := hblk
  have hSet : BlockAt p oF (plainDefaultSetup w ℓ) := h'.left
  have hLoop : BlockAt p (oF + 8) (zeroLoop (oF + 8)) := h'.right.left
  have hCls : BlockAt p (oF + 8 + 4) (closeCode dst) := h'.right.right
  have hW := wordsFor_eight_le (w := w) (ℓ := ℓ) hw
  set W := wordsFor w (8 * ℓ)
  refine (BlockPostTouched.param (Post := fun _ _ => True)
    (fun c => (c.data.regs regFp, c.data.regs regHp)) ?_).toBlockExitsTouched
  rintro ⟨fp, hp⟩
  set B0 := hp + plainDefaultExtra ℓ
  by_cases hValid : fp + dst < hbase ∧ hbase ≤ hp
  · obtain ⟨hd0, hbh⟩ := hValid
    have hB0_eq : B0 = hp + (9 * ℓ + 16) := rfl
    have hSetPT : BlockPostTouched (spec := spec) w M p oF 8
        (fun c => (c.data.regs regFp, c.data.regs regHp) = (fp, hp))
        (fun _ c₁ => zeroTchInv fp hp W c₁)
        (fun _ => B0) := by
      refine simple_blockPostTouched (plainDefaultSetup w ℓ) hSet rfl ?_
      rintro c _ heq _
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hfp, hhp⟩ := heq
      have hhpB : hp < B0 := by omega
      refine ⟨⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp +decide [plainDefaultSetup, exec, hfp]
      · simp +decide [plainDefaultSetup, exec, _root_.MainSecurity.RAMBinOp.eval, hhp, W]
      · simp +decide [plainDefaultSetup, exec]
      · simp +decide [plainDefaultSetup, exec, _root_.MainSecurity.RAMBinOp.eval, hhp, W]
      · unfold plainDefaultSetup
        simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
          _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
          xB, xF, u2, xD, regHp,
          Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
          at hhp hhpB ⊢
        rwa [hhp]
    have hbr : p[oF + 8]? = some (.branch (.eq xD regHp) ((oF + 8) + 2 + 2)) :=
      (hLoop.left (b₁ := [_]) (b₂ := zeroBodyCode ++ [.jump (oF + 8)])).singleton
    have hj : p[(oF + 8) + 1 + 2]? = some (.jump (oF + 8)) := by
      have := hLoop.get (i := 1 + zeroBodyCode.length) (by simp [zeroLoop])
      rw [← Nat.add_assoc] at this
      simpa [zeroLoop, zeroBodyCode] using this
    have hbody : BlockAt p ((oF + 8) + 1) zeroBodyCode := by
      have h'' : BlockAt p (oF + 8) ([RAMInstr.branch (.eq xD regHp) ((oF + 8) + 4)] ++
          (zeroBodyCode ++ [.jump (oF + 8)])) := by simpa [zeroLoop] using hLoop
      exact h''.right.left
    have hLoopRaw := BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B0)
      (.eq xD regHp) (zeroTchInv fp hp W) hbr hj
      (fun c pc' hI => by simpa [zeroTchInv, goto] using hI)
      (simple_blockPostTouched zeroBodyCode hbody rfl fun c _ ⟨⟨j, hjle, hfp', hhp', hxB', hxD'⟩,
        hne⟩ _ => by
        have hjlt : j < W := by
          simp only [condHolds, hxD', hhp', decide_eq_false_iff_not] at hne
          omega
        have hxDB : hp + 1 + j < B0 := by omega
        refine ⟨⟨j + 1, by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp +decide [zeroBodyCode, exec, hfp']
        · simp +decide [zeroBodyCode, exec, hhp']
        · simp +decide [zeroBodyCode, exec, hxB']
        · simp +decide [zeroBodyCode, exec, _root_.MainSecurity.RAMBinOp.eval, hxD', hxB']
          omega
        · unfold zeroBodyCode
          simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
            _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
            xD, u2, xB, Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true]
          rwa [hxD'])
    have hLoopPT : BlockPostTouched (spec := spec) w M p (oF + 8) 4
        (zeroTchInv fp hp W) (fun _ c₂ => c₂.data.regs regFp = fp) (fun _ => B0) :=
      hLoopRaw.mono (fun _ _ h => h)
        (fun _ _ _ _ _ ⟨⟨_, _, hfp₂, _⟩, _⟩ => hfp₂) (fun _ _ _ => le_rfl)
    have hClsPT : BlockPostTouched (spec := spec) w M p (oF + 8 + 4) 3
        (fun c₂ => c₂.data.regs regFp = fp) (fun _ _ => True) (fun _ => B0) :=
      simple_blockPostTouched (closeCode dst) hCls (closeCode_isSimpleAll dst) fun c₂ _ hfp₂ _ =>
        ⟨trivial, closeCode_tch (by rw [hfp₂]; omega)⟩
    have hSL := BlockPostTouched.seq hSetPT hLoopPT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ h2 => h2)
    exact (BlockPostTouched.seq hSL hClsPT (fun _ _ _ => le_rfl)
      (fun _ _ _ _ _ h2 => ⟨h2, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
      (fun _ _ h => h.1) (fun _ _ _ _ _ _ => trivial)
      (fun c _ hc => by simp only [Prod.mk.injEq] at hc; rw [hc.1.2])
  · refine BlockPostTouched.vacuous fun c _ ⟨heq, hd0, hbh⟩ => hValid ?_
    simp only [Prod.mk.injEq] at heq
    rw [heq.1] at hd0
    rw [heq.2] at hbh
    exact ⟨hd0, hbh⟩

theorem btpFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (ℓ : Nat) (bs : List (BitVec 8)) (hbase dst room oF : Nat) (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hblk : BlockAt p oF (btpFin w ℓ dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF (btpLen w ℓ)
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hbase ∧ 0 < hbase ∧
          hbase ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + btpExtra ℓ bs)) ∧
        BlobAt w c.data.mem hbase (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + btpExtra ℓ bs) := by
  by_cases hℓ : 9 * ℓ + 1 < 2 ^ w
  · simp only [btpFin, btpLen, hℓ, ↓reduceIte] at hblk ⊢
    have h' : BlockAt p oF (btpCheckCode ℓ dst ++
        ([RAMInstr.branch (.eq u2 u3) (oF + 11)] ++
          ([RAMInstr.store u1 u4] ++
            ([RAMInstr.jump (oF + 77)] ++ btpValidArm w ℓ dst oF)))) := hblk
    have hChk : BlockAt p oF (btpCheckCode ℓ dst) := h'.left
    have hBr : p[oF + 8]? = some (.branch (.eq u2 u3) (oF + 8 + 1 + 2)) :=
      h'.right.left.singleton
    have hInv : BlockAt p (oF + 8 + 1) [.store u1 u4] := h'.right.right.left
    have hJmp : p[oF + 8 + 1 + 1]? = some (.jump (oF + 8 + (1 + 2 + 66))) :=
      h'.right.right.right.left.singleton
    have hArm : BlockAt p (oF + 11)
        (btpValidSetup w ℓ ++ (deconvLoop (oF + 30) ++ closeCode dst)) :=
      h'.right.right.right.right
    have hSet : BlockAt p (oF + 11) (btpValidSetup w ℓ) := hArm.left
    have hLoop : BlockAt p (oF + 30) (deconvLoop (oF + 30)) := hArm.right.left
    have hCls : BlockAt p (oF + 30 + 44) (closeCode dst) := hArm.right.right
    have hw0 : 0 < w := by omega
    refine (BlockPostTouched.param (Post := fun _ _ => True)
      (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp,
        c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem)) ?_).toBlockExitsTouched
    rintro ⟨q0, fp, hp, x, m0⟩
    set B0 := hp + btpExtra ℓ bs
    by_cases hValid : (fp + dst + room ≤ hbase ∧ 0 < hbase ∧ hbase ≤ hp ∧
        Fits w (hp + btpExtra ℓ bs)) ∧ BlobAt w m0 hbase hp x (BitCodec.encode bs)
    · obtain ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩ := hValid
      have ⟨hmx, hbx, hxp, hunp⟩ := hBlob
      have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
        rw [encode_bytes_dB, frameF_length]
      have hw1 : 1 ≤ wordsFor w (BitCodec.encode bs).length := by
        unfold wordsFor
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        exact Nat.div_pos (by omega) hw0
      have hB_pos : 0 < btpExtra ℓ bs := by unfold btpExtra; split <;> omega
      have hChkDet := btpCheck_det (spec := spec) (M := M) ℓ dst oF hChk q0 fp hp x
        (btpExtra ℓ bs) m0 hw hℓ hfit (by omega)
      have hChkPT : BlockPostTouched (spec := spec) w M p oF 8
          (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
            c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x)
          (fun _ c₁ => BtpCheckPost ℓ fp hp dst x m0 q0 c₁)
          (fun _ => B0) := by
        refine blockPostTouched_of_det hChkDet fun c _ ⟨_, hfp, _, hm, hx0⟩ => ?_
        apply execs_touchedBelow
        have hfpd1 : fp + dst + 1 = fp + (dst + 1) := by omega
        have hd1B : fp + (dst + 1) < B0 := by omega
        have hxB : x < B0 := by omega
        unfold btpCheckCode
        simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
          _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
          xB, u1, u2, u3, u4, xA, regFp,
          Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
          at hfp hm hx0 hd1B hxB ⊢
        rw [hfp, hfpd1, hm, hx0]
        exact ⟨hd1B, hxB⟩
      have hElsePT : BlockPostTouched (spec := spec) w M p (oF + 8 + 1) 1
          (fun c => c.data.regs u1 < B0) (fun _ _ => True) (fun _ => B0) :=
        simple_blockPostTouched [.store u1 u4] hInv rfl fun c _ hu1 _ =>
          ⟨trivial, by simpa [InstrsTouchedBelow, InstrTouchedBelow] using hu1⟩
      by_cases hbs : bs.length = ℓ
      · have hfit' : Fits w (hp + (44 * ℓ + 50)) := by simpa [btpExtra, hbs] using hfit
        have hB0_eq : B0 = hp + (44 * ℓ + 50) := by simp [B0, btpExtra, hbs]
        have hl' : (BitCodec.encode bs).length = 9 * ℓ + 1 := by rw [hl, hbs]
        have hxp' : x + 1 + wordsFor w (9 * ℓ + 1) ≤ hp := by rwa [hl'] at hxp
        have hSetDet := btpSetup_det (spec := spec) (M := M) ℓ bs (oF + 11) hSet q0 fp hp dst x m0
          hw hfit' (by omega)
        have hSetPT : BlockPostTouched (spec := spec) w M p (oF + 11) 19
            (BtpCheckPost ℓ fp hp dst x m0 q0)
            (fun _ c₁ => DeconvInv w (x + 1) (hp + 2) ℓ bs.length bs (btpM1 m0 hp ℓ)
              (btpRs w ℓ fp hp x) q0 ℓ c₁)
            (fun _ => B0) := by
          refine (blockPostTouched_of_det hSetDet fun c _ ⟨_, _, hhp, _, hxB, _⟩ => ?_).mono
            (fun _ _ h => h)
            (fun _ c₁ _ _ _ hI => by rwa [hbs])
            (fun _ _ _ => le_rfl)
          apply execs_touchedBelow
          have hhpB : hp < B0 := by omega
          have hhp1B : hp + 1 < B0 := by omega
          have hhp2B : hp + 1 + 1 < B0 := by omega
          unfold btpValidSetup
          simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
            _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
            xA, xB, xF, u3, xE, xD, u4, u2, xW, xMask, xS, xP, regHp,
            Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true, Nat.reduceEqDiff]
            at hhp hxB hhpB hhp1B hhp2B ⊢
          rw [hhp, hxB]
          exact ⟨hhpB, hhp1B, hhp2B⟩
        have hlow1 : ∀ y < hp, btpM1 m0 hp ℓ y = m0 y := fun y hy => by
          simp [btpM1, show y ≠ hp + 2 by omega, show y ≠ hp + 1 by omega, show y ≠ hp by omega]
        have hLoopPT := deconvLoop_postTouched_of_blob (spec := spec) (w := w) (M := M) (p := p)
          (oF + 30) hbase hp x (hp + 2) ℓ q0 B0 bs m0 (btpM1 m0 hp ℓ) (btpRs w ℓ fp hp x) hw
          (fits_mono hfit' (by omega))
          (fits_mono hfit' (by omega))
          (fits_mono hfit' (by
            rw [hbs]
            have := div_lt_wordsFor hw0 (show 9 * ℓ < 9 * ℓ + 1 by omega)
            omega))
          (fits_mono hfit' (by have := Nat.div_le_self (8 * ℓ) w; omega))
          hBlob hlow1 (by omega) (by omega)
          (fun j hj => by have := Nat.div_le_self (8 * j) w; omega)
          hLoop
        have hClsPT : BlockPostTouched (spec := spec) w M p (oF + 30 + 44) 3
            (DeconvInv w (x + 1) (hp + 2) ℓ bs.length bs (btpM1 m0 hp ℓ)
              (btpRs w ℓ fp hp x) q0 0)
            (fun _ _ => True) (fun _ => B0) := by
          refine simple_blockPostTouched (closeCode dst) hCls (closeCode_isSimpleAll dst) ?_
          intro c₂ _ hI _
          have hfp₂ : c₂.data.regs regFp = fp := by
            rw [hI.2.2.2.2.2.2.2.2.2.2.1 regFp (by decide) (by decide) (by decide)]
            simp [btpRs, regFp, regHp]
          exact ⟨trivial, closeCode_tch (by rw [hfp₂]; omega)⟩
        have hA1 := BlockPostTouched.seq hSetPT hLoopPT (fun _ _ _ => le_rfl)
          (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ h2 => h2)
        have hArmPT := BlockPostTouched.seq hA1 hClsPT (fun _ _ _ => le_rfl)
          (fun _ _ _ _ _ h2 => ⟨h2, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)
        have hItePT := BlockPostTouched.ite (Pre := BtpCheckPost ℓ fp hp dst x m0 q0)
          (Post := fun _ _ => True) (.eq u2 u3) hBr hJmp hArmPT hElsePT
          (fun c _ hc _ => ⟨by simpa [BtpCheckPost, goto] using hc, le_rfl, fun _ _ => trivial⟩)
          (fun c _ hc _ => ⟨by simp [goto, hc.2.2.2.2.2.1]; omega, le_rfl, fun _ _ => trivial⟩)
        exact (BlockPostTouched.seq hChkPT hItePT (fun _ _ _ => le_rfl)
          (fun _ _ _ _ _ h1 => ⟨h1, le_rfl⟩) (fun _ _ _ _ _ _ _ => trivial)).mono
          (fun c _ ⟨heq, _⟩ => by
            simp only [Prod.mk.injEq] at heq
            obtain ⟨hq, hfp, hhp, hx_eq, hm⟩ := heq
            rw [hfp, hm] at hx_eq
            exact ⟨hq, hfp, hhp, hm, hx_eq⟩)
          (fun _ _ _ _ _ _ => trivial)
          (fun c _ ⟨heq, _⟩ => by simp only [Prod.mk.injEq] at heq; rw [heq.2.2.1])
      · have hm_ne : m0 x ≠ 9 * ℓ + 1 := by rw [hmx, hl]; omega
        have hArmVac : BlockPostTouched (spec := spec) w M p (oF + 8 + 1 + 2) 66
            (fun _ => False) (fun _ _ => True) (fun _ => B0) :=
          BlockPostTouched.vacuous fun _ _ h => h
        have hItePT := BlockPostTouched.ite (Pre := BtpCheckPost ℓ fp hp dst x m0 q0)
          (Post := fun _ _ => True) (.eq u2 u3) hBr hJmp hArmVac hElsePT
          (fun c _ hc hcond => by
            obtain ⟨_, _, _, _, _, _, _, hu2, hu3, _⟩ := hc
            simp only [condHolds, hu2, hu3, decide_eq_true_eq] at hcond
            exact (hm_ne hcond).elim)
          (fun c _ hc _ => ⟨by simp [goto, hc.2.2.2.2.2.1]; omega, le_rfl, fun _ _ => trivial⟩)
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
  · simp only [btpFin, btpLen, hℓ, ↓reduceIte] at hblk ⊢
    refine (simple_blockPostTouched (Post := fun _ _ => True) (btpNoneFin dst) hblk rfl
      ?_).toBlockExitsTouched
    intro c _ ⟨⟨hdr, _, hbh, _⟩, _⟩ _
    have hB_pos : 0 < btpExtra ℓ bs := by unfold btpExtra; split <;> omega
    have hd0 : c.data.regs regFp + dst < c.data.regs regHp + btpExtra ℓ bs := by omega
    refine ⟨trivial, ?_⟩
    unfold btpNoneFin
    simp only [InstrsTouchedBelow, InstrTouchedBelow, exec, _root_.MainSecurity.RAMData.set,
      _root_.MainSecurity.RAMBinOp.eval, Function.update_apply,
      u1, u2, regFp, regHp, Fin.mk.injEq, reduceCtorEq, ↓reduceIte, true_and, and_true]
      at hd0 ⊢
    exact hd0

theorem plainDefaultOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (plainDefaultOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicPlainTbl_OK ℓ Pt w B hw .plainDefault _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => plainDefaultFin w ℓ dst oF) 15
    (fun _ => plainDefaultExtra ℓ) hA le_rfl
    (fun _ => by simp only [Expr.cost, plainDefaultOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk _ hb ι spec _ _
  refine (plainDefaultFin_exitsTouched ℓ hb dst (oP + la) hw hblk).mono
    (fun c _ ⟨hP, _, _⟩ =>
      ⟨framePre_win_lt_hb hP (j := 0) (by omega), hP.2.2.2.2.1⟩)
    (fun _ _ _ => le_rfl)

theorem plainToBytesOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (plainToBytesOp ℓ Pt w) :=
  convOp_OKT w B hw (plainToBytesSpec ℓ Pt)

theorem fitPlainOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (fitPlainOp ℓ Pt w) :=
  deconvOp_OKT w B hw (fitPlainSpec ℓ Pt)

theorem bytesToPlainOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (bytesToPlainOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (atomicPlainTbl_OK ℓ Pt w B hw .bytesToPlain _ rfl) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => btpFin w ℓ dst oF) (btpLen w ℓ)
    (fun ρ => btpExtra ℓ (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, bytesToPlainOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (btpFin_exitsTouched ℓ (a.eval ρ) hb dst room (oP + la) hroom
    hw hblk).mono
    (fun c _ ⟨hP, _, hr⟩ => by
      obtain ⟨_, _, hb0, hw', hbh, hfit, _⟩ := hP
      exact ⟨⟨hw', hb0, hbh, hfit⟩, hr.2.2⟩)
    (fun _ _ _ => le_rfl)

theorem atomicPlainTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicPlainTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicPlainTbl, reduceCtorEq, Option.some.injEq] at h
  case plainDefault => subst h; exact plainDefaultOp_OKT ℓ Pt w B hw
  case plainToBytes => subst h; exact plainToBytesOp_OKT ℓ Pt w B hw
  case fitPlain => subst h; exact fitPlainOp_OKT ℓ Pt w B hw
  case bytesToPlain => subst h; exact bytesToPlainOp_OKT ℓ Pt w B hw

end PlainOps

end Computational.Proofs.WordRAM.Compile.Touched.Inline.StandaloneWire
