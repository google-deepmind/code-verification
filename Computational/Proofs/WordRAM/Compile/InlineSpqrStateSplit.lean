/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseBlockDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Macro-free `.spqrStateSplit` entry (`InlineSpqrStateSplit`, lane L1)

Untrusted. Unconditional macro-free Word-RAM inline entry at `64 ≤ w` (and every `B`) for
`AtomicPureOp.spqrStateSplit` (`4,144 ≤ 4,221` instructions, `R = 7`, `W = fun _ => 0`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps spqrStatePartsT)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (FlatPqState spqrMDecode SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure (spqrMDecode_none_iff spqrMDecode_some)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase spqrV1ListCost
  spqrParseBlock spqrParseBlock_length sp_spqrParseBlock)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseBlockDet (spqrParseTimeBound50 spqrParseBlock_det)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut (spqrOutBound
  spqrSplitOutLen spqrSplitOut spqrSplitOut_length sp_spqrSplitOut spqrSplitOut_none_det spqrSplitOut_some_det)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r singleTbl_OK singleTbl_bnd)

/-! ## 1. Finisher code, static sizes, and extra step/heap budget -/

@[expose] def spqrStateSplitFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  spqrParseBlock w dst oF ++ spqrSplitOut rHpBase w dst (oF + 1573)

@[simp] theorem spqrStateSplitFin_length (w dst oF : Nat) : (spqrStateSplitFin w dst oF).length = 4144 := by
  simp [spqrStateSplitFin, spqrSplitOutLen]

@[expose] def spqrStateSplitX (bs : Bytes) : Nat := 50 * bs.length + 14100000

private theorem finW_spqrStateSplit {N w : Nat} (hw : 64 ≤ w) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => spqrStateSplitFin w dst oF) 4144 2 0 := fun _ dst oF hd ho =>
  ⟨spqrStateSplitFin_length w dst oF, Nat.le_of_eq (wideSum_of_smallP (by omega)
    (smallP_append.mpr ⟨sp_spqrParseBlock hwN (by omega) (by omega),
      sp_spqrSplitOut rHpBase (Nat.le_trans hw hwN) hwN (by omega) (by unfold spqrSplitOutLen; omega)⟩))⟩

private theorem spqrV1ListCost_le_of_valid {st : FlatPqState} {n : Nat} (hv : st.Valid n) :
    spqrV1ListCost st ≤ 18 * n := by
  have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold spqrV1ListCost; omega

/-! ## 2. Deterministic execution of `spqrStateSplitFin` -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem det_seq_ex {o la lb l tA tB t : Nat} {Pre Mid Post : RAMCfg numRegs → Prop}
    (hA : ∃ gA, DetB (spec := spec) w M p o la Pre gA (fun _ c1 => Mid c1) tA)
    (hB : ∃ gB, DetB (spec := spec) w M p (o + la) lb Mid gB (fun _ c2 => Post c2) tB)
    (hl : la + lb = l) (ht : tA + tB ≤ t) :
    ∃ g, DetB (spec := spec) w M p o l Pre g (fun _ c2 => Post c2) t := by
  subst hl; obtain ⟨gA, dA⟩ := hA; obtain ⟨gB, dB⟩ := hB
  exact ⟨fun c => gB (gA c), ((det_seq dA dB) (fun _ _ _ h => h)).mono' (fun _ h => h) (fun _ _ _ h => h.2) ht⟩

private theorem spqrSplitOut_bridge (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs : Bytes) (dst oOut hb_base fp hp x q0 : Nat) (m0 : Nat → Nat) (hw : 64 ≤ w)
    (hbOut : BlockAt p oOut (spqrSplitOut rHpBase w dst oOut))
    (hdst : fp + dst < hb_base) (hbh : hb_base ≤ hp)
    (hBlob : BlobAt w m0 hb_base hp x (BitCodec.encode bs))
    (hfBs : Fits w (9 * bs.length + 1)) (hfit : Fits w (hp + spqrStateSplitX bs)) :
    ∃ g, DetB (spec := spec) w M p oOut 2571
      (fun c => c.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c) g
      (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧
        hp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ hp + spqrStateSplitX bs ∧
        (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) ((atomicPureOps ℓ Pt).eval .spqrStateSplit bs)
          (c'.data.mem (fp + dst)))
      (match spqrMDecode bs with | some st => spqrOutBound st | none => 10) := by
  have hfDst : Fits w (fp + dst) := fits_mono hfit (by omega)
  refine det_param _ (fun c => (c.data.regs regHp, c.data.mem))
    (fun ⟨hpDyn, m_mid⟩ c => (c.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c) ∧ c.data.regs regHp = hpDyn ∧ c.data.mem = m_mid) _
    (fun _ h => ⟨h, rfl, rfl⟩) fun ⟨hpDyn, m_mid⟩ => ?_
  by_cases hBnd : hp + 256 ≤ hpDyn ∧ hpDyn ≤ hp + 256 + 3 * bs.length
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oOut 2571 _ id (fun _ _ => False)).mono'
      (fun _ ⟨⟨_, _, _, _, hlo, hhi, _⟩, hhp, _⟩ => hBnd ⟨hhp ▸ hlo, hhp ▸ hhi⟩) (fun _ _ _ h _ => h.elim) le_rfl⟩
  rcases hdec : spqrMDecode bs with _ | st
  · have heval_none : (atomicPureOps ℓ Pt).eval .spqrStateSplit bs = none := (spqrMDecode_none_iff bs ℓ Pt).mp hdec
    obtain ⟨gN, dN⟩ := spqrSplitOut_none_det (spec := spec) (w := w) (M := M) (p := p)
      ℓ Pt rHpBase dst oOut hb_base fp hpDyn q0 m_mid hw hbOut (by omega) hfDst
    rw [show spqrSplitOutLen = 2571 from rfl] at dN
    exact ⟨gN, dN.mono' (fun _ ⟨⟨_, hq, hfp, _, _, _, hmdec⟩, hhp, hmem⟩ => by rw [hdec] at hmdec; exact ⟨hq, hfp, hhp, hmdec, fun a _ _ => congrFun hmem a⟩)
      (fun _ _ ⟨⟨_, _, _, hlow0, _, _, _⟩, _, hmem0⟩ ⟨hq', hfp', hhp', hlow', hR'⟩ _ =>
        ⟨hq', hfp', by omega, by rw [hhp']; unfold spqrStateSplitX; omega,
          fun a ha hne => (hlow' a (by omega) hne).trans (by rw [← hmem0]; exact hlow0 a ha), by rwa [heval_none]⟩) le_rfl⟩
  · obtain ⟨hstV, heval_all⟩ := spqrMDecode_some hdec
    have heval_some : (atomicPureOps ℓ Pt).eval .spqrStateSplit bs = some (st.toParts bs) := heval_all ℓ Pt
    have hlc_le := spqrV1ListCost_le_of_valid hstV
    have hout_eq : spqrOutBound st = spqrV1ListCost st + 14000000 := rfl
    obtain ⟨gS, dS⟩ := spqrSplitOut_some_det (spec := spec) (w := w) (M := M) (p := p)
      ℓ Pt rHpBase dst oOut hb_base fp hp hpDyn x q0 m0 bs st hw hbOut hBnd.1 hdst hbh hBlob hstV hfBs hfDst
      (fits_mono hfit (by unfold spqrStateSplitX; omega))
    rw [show spqrSplitOutLen = 2571 from rfl] at dS
    exact ⟨gS, dS.mono' (fun _ ⟨⟨hrb, hq, hfp, hlow, _, _, hmdec⟩, hhp, _⟩ => by rw [hdec, hhp] at hmdec; exact ⟨hq, hfp, hhp, hmdec.1, hrb, fun a ha _ => hlow a ha, hmdec.2⟩)
      (fun _ _ _ ⟨hq', hfp', hlo', hhi', hlow', hR'⟩ _ =>
        ⟨hq', hfp', by omega, by unfold spqrStateSplitX; omega, hlow', by rwa [heval_some]⟩) le_rfl⟩

theorem spqrStateSplitFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs : Bytes) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (spqrStateSplitFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 4144
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + spqrStateSplitX bs)) ∧
        Fits w (9 * bs.length + 1) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ c.data.regs regHp + spqrStateSplitX bs ∧
        (∀ a, a < c.data.regs regHp → a ≠ c.data.regs regFp + dst → c'.data.mem a = c.data.mem a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) ((atomicPureOps ℓ Pt).eval .spqrStateSplit bs)
          (c'.data.mem (c.data.regs regFp + dst))) (spqrStateSplitX bs) := by
  have hbOut : BlockAt p (oF + 1573) (spqrSplitOut rHpBase w dst (oF + 1573)) := blk_r 1573 hblk (spqrParseBlock_length w dst oF)
  refine det_param _ (fun c => (c.queries, c.data.regs regFp, c.data.regs regHp, c.data.mem (c.data.regs regFp + (dst + 1)), c.data.mem))
    (fun ⟨q0, fp, hp, x, m0⟩ c =>
      c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x ∧
      (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + spqrStateSplitX bs)) ∧
      Fits w (9 * bs.length + 1) ∧ BlobAt w m0 hb_base hp x (BitCodec.encode bs)) _
    (fun _ ⟨hP, hfB, hB⟩ => ⟨rfl, rfl, rfl, rfl, rfl, hP, hfB, hB⟩) fun ⟨q0, fp, hp, x, m0⟩ => ?_
  by_cases hV : (fp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ hp ∧ Fits w (hp + spqrStateSplitX bs)) ∧
      Fits w (9 * bs.length + 1) ∧ BlobAt w m0 hb_base hp x (BitCodec.encode bs)
  swap
  · exact ⟨id, (det_vac (spec := spec) (w := w) (M := M) (p := p) oF 4144 _ id (fun _ _ => False)).mono'
      (fun _ ⟨_, _, _, _, _, hP, hfB, hB⟩ => hV ⟨hP, hfB, hB⟩) (fun _ _ _ h _ => h.elim) le_rfl⟩
  obtain ⟨⟨hdr, -, hbh, hfit⟩, hfBs, hBlob⟩ := hV
  obtain ⟨gP, hP0⟩ := spqrParseBlock_det (spec := spec) (M := M) (fp := fp) (q0 := q0)
    dst oF hblk.left hw (by omega) hBlob (fits_mono hfit (by unfold spqrStateSplitX; omega))
  have dP : ∃ g, DetB (spec := spec) w M p oF 1573
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0 ∧ m0 (fp + (dst + 1)) = x) g
      (fun _ c1 => c1.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c1) (spqrParseTimeBound50 bs) :=
    ⟨gP, hP0.mono' (fun _ ⟨hq, hfp, hhp, hm, hx⟩ => ⟨hq, hfp, hhp, by rw [hm, show fp + dst + 1 = fp + (dst + 1) by omega, hx], fun a _ => by rw [hm]⟩) (fun _ _ _ h => h) le_rfl⟩
  have htime_le : spqrParseTimeBound50 bs + (match spqrMDecode bs with | some st => spqrOutBound st | none => 10) ≤ spqrStateSplitX bs := by
    unfold spqrParseTimeBound50 spqrStateSplitX
    rcases hdec : spqrMDecode bs with _ | st
    · dsimp only; omega
    · dsimp only; have := spqrV1ListCost_le_of_valid (spqrMDecode_some hdec).1; show _ + (spqrV1ListCost st + 14000000) ≤ _; omega
  obtain ⟨gAll, hgAll⟩ := det_seq_ex (l := 4144) dP
    (spqrSplitOut_bridge ℓ Pt bs dst (oF + 1573) hb_base fp hp x q0 m0 hw hbOut (by omega) hbh hBlob hfBs hfit) (by decide) htime_le
  exact ⟨gAll, hgAll.mono' (fun _ ⟨hq, hfp, hhp, hm, hx, _, _, _⟩ => ⟨hq, hfp, hhp, hm, hx⟩)
    (fun _ _ ⟨hq, hfp, hhp, hm, _, _, _, _⟩ hpost _ => by rw [hq, hfp, hhp, hm]; exact hpost) le_rfl⟩

end Det

/-! ## 3. `GenOK`, inline table `atomicSpqrStateSplitTbl`, and `TblBnd` -/

section Table

@[expose] def codeSpqrStateSplit (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => spqrStateSplitFin w dst oF)

private theorem genW_spqrStateSplit {N w : Nat} (hw : 64 ≤ w) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeSpqrStateSplit w ga la) (la + 4144) (opReq ra) (La + 0) :=
  genW_un hA (finW_spqrStateSplit hw hwN) le_rfl

variable (ℓ : Nat) (Pt : Type)

private theorem gen_spqrStateSplit [BitCodec Pt] {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateSplit))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeSpqrStateSplit w ga la) (la + 4144) (opReq ra)
      (fun ρ => Xa ρ + spqrStateSplitX (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateSplit a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeSpqrStateSplit, codeUn, List.length_append, hlA, spqrStateSplitFin_length],
    fun ρ => tA ρ + spqrStateSplitX (a.eval ρ), fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSpqrStateSplit, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateSplit a) a
    offs dst room oP la 4144 tA (fun ρ => spqrStateSplitX (a.eval ρ))
    (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb_base {ι} {spec} _ _ => ?_
  obtain ⟨g, hg⟩ := spqrStateSplitFin_det (spec := spec) (w := w) (M := M) (p := p)
    ℓ Pt (a.eval ρ) hb_base dst room (oP + la) (by omega) hw (blk_r la hblk (hlA offs (dst + 1) oP))
  exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ =>
      ⟨⟨hw', hb0, hbh, hfit⟩, (enc_len (a.eval ρ)) ▸ hR.2.1, hR.2.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) le_rfl⟩

@[expose] def spqrStateSplitOp (w : Nat) : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit where
  code := codeSpqrStateSplit w; len := fun la => la + 4144; req := opReq; x := spqrStateSplitX

theorem spqrStateSplitOp_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (spqrStateSplitOp ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  fun _ _ a ga la ra Xa hA => gen_spqrStateSplit ℓ Pt hw a ga la ra Xa hA

theorem spqrStateSplitOp_req_le (w ra : Nat) : (spqrStateSplitOp ℓ Pt w).req ra ≤ ra + 7 := by
  show max 2 (ra + 1) ≤ ra + 7; omega

theorem spqrStateSplitOp_len_le (w la : Nat) :
    (spqrStateSplitOp ℓ Pt w).len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit := by
  show la + 4144 ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit; omega

theorem spqrStateSplitOp_genW_193 {w : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (ga : Gen) (la ra La : Nat) (hA : GenW (2 ^ 193) ga la ra La) :
    GenW (2 ^ 193) ((spqrStateSplitOp ℓ Pt w).code ga la) ((spqrStateSplitOp ℓ Pt w).len la)
      ((spqrStateSplitOp ℓ Pt w).req ra) ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La) :=
  genW_mono_L (genW_spqrStateSplit hw (hw192.trans (by decide)) ga la ra La hA) (by omega)

@[expose] def atomicSpqrStateSplitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateSplit => some (spqrStateSplitOp ℓ Pt w)
  | _ => none

private theorem atomicSpqrStateSplitTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicSpqrStateSplitTbl ℓ Pt w o = some io) :
    ∃ heq : o = .spqrStateSplit, heq ▸ io = spqrStateSplitOp ℓ Pt w := by
  cases o <;> simp only [atomicSpqrStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
  exact ⟨rfl, h.symm⟩

theorem atomicSpqrStateSplitTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrStateSplitTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSpqrStateSplitTbl_supp ℓ Pt w) (spqrStateSplitOp_OK ℓ Pt w B hw)

theorem atomicSpqrStateSplitTbl_covers_spqrStateSplit (w : Nat) :
    (atomicSpqrStateSplitTbl ℓ Pt w).Covers AtomicPureOp.spqrStateSplit := by
  simp [InlineTbl.Covers, atomicSpqrStateSplitTbl]

theorem atomicSpqrStateSplitTbl_bnd0 (w : Nat) (hw : 64 ≤ w) {N : Nat} (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ v, (atomicPureOps ℓ Pt).ioW .spqrStateSplit v ≤ s .spqrStateSplit v) :
    TblBnd (atomicSpqrStateSplitTbl ℓ Pt w)
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * s o v) 7 4221 N (fun _ => 0) :=
  singleTbl_bnd (atomicSpqrStateSplitTbl_supp ℓ Pt w)
    (fun v => by
      have hcost : (atomicPureOps ℓ Pt).cost .spqrStateSplit = 11200 := rfl
      have hio : v.length / 32 + 1 ≤ (atomicPureOps ℓ Pt).ioW .spqrStateSplit v := by
        unfold Ops.ioW; simp only [Ty.io, AtomicSort.io]; omega
      have := hs v; show spqrStateSplitX v ≤ 1600 * (atomicPureOps ℓ Pt).cost .spqrStateSplit + 1600 * s .spqrStateSplit v
      unfold spqrStateSplitX; rw [hcost]; omega)
    (spqrStateSplitOp_req_le ℓ Pt w) (fun la => by show la + 4144 ≤ la + 4221; omega)
    (fun ga la ra La hA => genW_mono_L (genW_spqrStateSplit hw hwN ga la ra La hA) (by omega))

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
