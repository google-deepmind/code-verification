/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Macro-free `.spqrStateSplit` entry (`InlineSpqrStateSplit`, lane L1)

Untrusted. Unconditional macro-free Word-RAM inline entry at `64 ≤ w` (and every `B`) for
`AtomicPureOp.spqrStateSplit` (`4,144 ≤ 4,221` instructions, `R = 7`, `W = fun _ => 0`),
with unified `DetTB` proof yielding both `OK` and `OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps
  spqrStatePartsT)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP smallP_append
  wideSum_of_smallP FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched InlineOp.OKT
  InlineOp.OKT.of_OK InlineTbl.OKT genTouched_un)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (DetTB detTAt_intro
  detTAt_step_detTB detTAt_step_detTB_end detTB_toDetB detTB_toBlockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (FlatPqState spqrMDecode
  SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure (spqrMDecode_none_iff
  spqrMDecode_some)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase spqrV1ListCost
  spqrParseBlock spqrParseBlock_length sp_spqrParseBlock)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet (spqrParseTimeBound50
  spqrParseBlock_detTB)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut (spqrOutBound
  spqrSplitOutLen spqrSplitOut spqrSplitOut_length sp_spqrSplitOut spqrSplitOut_none_detTB
  spqrSplitOut_some_detTB)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline (blk_r singleTbl_OK
  singleTbl_bnd)

/-! ## 1. Finisher code, static sizes, and extra step/heap budget -/

@[expose] def spqrStateSplitFin (w dst oF : Nat) : List (RAMInstr numRegs) :=
  spqrParseBlock w dst oF ++ spqrSplitOut rHpBase w dst (oF + 1573)

@[simp] theorem spqrStateSplitFin_length (w dst oF : Nat) :
    (spqrStateSplitFin w dst oF).length = 4144 := by simp [spqrStateSplitFin, spqrSplitOutLen]

@[expose] def spqrStateSplitX (bs : Bytes) : Nat := 50 * bs.length + 14100000

private theorem finW_spqrStateSplit {N w : Nat} (hw : 64 ≤ w) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => spqrStateSplitFin w dst oF) 4144 2 0 := fun _ dst oF hd ho =>
  ⟨spqrStateSplitFin_length w dst oF, Nat.le_of_eq (wideSum_of_smallP (by omega)
    (smallP_append.mpr ⟨sp_spqrParseBlock hwN (by omega) (by omega),
      sp_spqrSplitOut rHpBase (Nat.le_trans hw hwN) hwN (by omega)
        (by unfold spqrSplitOutLen; omega)⟩))⟩

private theorem spqrV1ListCost_le_of_valid {st : FlatPqState} {n : Nat} (hv : st.Valid n) :
    spqrV1ListCost st ≤ 18 * n := by
  have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold spqrV1ListCost; omega

/-! ## 2. Unified `DetTB` execution of `spqrStateSplitFin` -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

private theorem spqrStateSplitFin_detTB (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs : Bytes) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (spqrStateSplitFin w dst oF)) :
    DetTB (spec := spec) w M p oF 4144
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + spqrStateSplitX bs)) ∧
        Fits w (9 * bs.length + 1) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + spqrStateSplitX bs ∧
        (∀ a, a < c.data.regs regHp → a ≠ c.data.regs regFp + dst →
          c'.data.mem a = c.data.mem a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) ((atomicPureOps ℓ Pt).eval .spqrStateSplit bs)
          (c'.data.mem (c.data.regs regFp + dst)))
      (spqrStateSplitX bs) (fun c => c.data.regs regHp + spqrStateSplitX bs) := by
  have hbOut : BlockAt p (oF + 1573) (spqrSplitOut rHpBase w dst (oF + 1573)) :=
    blk_r 1573 hblk (spqrParseBlock_length w dst oF)
  refine detTAt_intro fun c0 ⟨⟨hdr, _, hbh, hfit⟩, hfBs, hBlob⟩ => ?_
  set q0 := c0.queries; set fp := c0.data.regs regFp; set hp := c0.data.regs regHp
  set m0 := c0.data.mem; set x := m0 (fp + (dst + 1)); set B0 := hp + spqrStateSplitX bs
  have hfDst : Fits w (fp + dst) := fits_mono hfit (by dsimp only [B0]; unfold spqrStateSplitX; omega)
  have dP := spqrParseBlock_detTB (spec := spec) (M := M) (fp := fp) (q0 := q0)
    dst oF hblk.left hw (by omega) hBlob (fits_mono hfit (by dsimp only [B0]; unfold spqrStateSplitX; omega))
  refine detTAt_step_detTB dP ⟨rfl, rfl, rfl, by show m0 (fp + dst + 1) = x; rw [Nat.add_assoc],
      fun _ _ => rfl⟩ (by dsimp only [B0]; unfold spqrStateSplitX; omega)
    (fun c1 ⟨hrb, hq1, hfp1, hlow1, hlo1, hhi1, hmdec⟩ => ?_)
    rfl (by omega) (by unfold spqrParseTimeBound50 spqrStateSplitX; omega)
  set hpDyn := c1.data.regs regHp
  rcases hdec : spqrMDecode bs with _ | st
  · rw [hdec] at hmdec
    have heval : (atomicPureOps ℓ Pt).eval .spqrStateSplit bs = none :=
      (spqrMDecode_none_iff bs ℓ Pt).mp hdec
    have dN := spqrSplitOut_none_detTB (spec := spec) (M := M) ℓ Pt rHpBase dst (oF + 1573)
      hb_base fp hpDyn q0 B0 c1.data.mem hw hbOut (by omega) hfDst
      (by dsimp only [B0]; unfold spqrStateSplitX; omega)
    rw [show spqrSplitOutLen = 2571 from rfl] at dN
    exact detTAt_step_detTB_end dN ⟨hq1, hfp1, rfl, hmdec, fun _ _ _ => rfl⟩ le_rfl
      (fun c2 ⟨hq2, hfp2, hhp2, hlow2, hR2⟩ =>
        ⟨hq2, hfp2, by omega, by rw [hhp2]; dsimp only [B0]; unfold spqrStateSplitX; omega,
         fun a ha hne => (hlow2 a (by omega) hne).trans (hlow1 a ha), by rwa [heval]⟩)
      rfl (by omega) (by unfold spqrParseTimeBound50 spqrStateSplitX; omega)
  · rw [hdec] at hmdec
    obtain ⟨hstV, heval_all⟩ := spqrMDecode_some hdec
    have heval : (atomicPureOps ℓ Pt).eval .spqrStateSplit bs = some (st.toParts bs) :=
      heval_all ℓ Pt
    have hlc := spqrV1ListCost_le_of_valid hstV
    have hout_eq : spqrOutBound st = spqrV1ListCost st + 14000000 := rfl
    have hleB : hpDyn + spqrOutBound st ≤ B0 := by
      dsimp only [B0]; unfold spqrStateSplitX; omega
    have dS := spqrSplitOut_some_detTB (spec := spec) (M := M) ℓ Pt rHpBase dst (oF + 1573)
      hb_base fp hp hpDyn x q0 B0 m0 bs st hw hbOut hlo1 (by omega) hbh hBlob hstV hfBs hfDst
      (fits_mono hfit hleB) hleB
    rw [show spqrSplitOutLen = 2571 from rfl] at dS
    exact detTAt_step_detTB_end dS ⟨hq1, hfp1, rfl, hmdec.1, hrb, fun a ha _ => hlow1 a ha, hmdec.2⟩
      le_rfl (fun c2 ⟨hq2, hfp2, hlo2, hhi2, hlow2, hR2⟩ =>
        ⟨hq2, hfp2, by omega, by dsimp only [B0]; unfold spqrStateSplitX; omega, hlow2, by rwa [heval]⟩)
      rfl (by omega) (by unfold spqrParseTimeBound50 spqrStateSplitX; rw [hdec]; dsimp only; omega)

theorem spqrStateSplitFin_det (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (bs : Bytes) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (spqrStateSplitFin w dst oF)) :
    ∃ g, DetB (spec := spec) w M p oF 4144
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧ hb_base ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + spqrStateSplitX bs)) ∧
        Fits w (9 * bs.length + 1) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs)) g
      (fun c c' => c'.queries = c.queries ∧ c'.data.regs regFp = c.data.regs regFp ∧
        c.data.regs regHp ≤ c'.data.regs regHp ∧
        c'.data.regs regHp ≤ c.data.regs regHp + spqrStateSplitX bs ∧
        (∀ a, a < c.data.regs regHp → a ≠ c.data.regs regFp + dst →
          c'.data.mem a = c.data.mem a) ∧
        Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb_base (c'.data.regs regHp)
          c'.data.mem (.opt spqrStatePartsT) ((atomicPureOps ℓ Pt).eval .spqrStateSplit bs)
          (c'.data.mem (c.data.regs regFp + dst))) (spqrStateSplitX bs) :=
  detTB_toDetB (spqrStateSplitFin_detTB ℓ Pt bs hb_base dst room oF hroom hw hblk)

end Det

/-! ## 3. `GenOK`, `OKT`, inline table `atomicSpqrStateSplitTbl`, and `TblBnd` -/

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
  refine ⟨fun offs dst oP => by
      simp only [codeSpqrStateSplit, codeUn, List.length_append, hlA, spqrStateSplitFin_length],
    fun ρ => tA ρ + spqrStateSplitX (a.eval ρ),
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeSpqrStateSplit, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateSplit a) a
    offs dst room oP la 4144 tA (fun ρ => spqrStateSplitX (a.eval ρ)) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    fun ρ hb_base {ι} {spec} _ _ => ?_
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

/-- **SR-04: `InlineOp.OKT` for `.spqrStateSplit`**, unconditional for `64 ≤ w`. -/
theorem spqrStateSplitOp_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrStateSplitOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (spqrStateSplitOp_OK ℓ Pt w B hw) fun M Γ a ga la ra Xa hA => ?_
  refine genTouched_un _ a (fun _ dst oF => spqrStateSplitFin w dst oF) 4144
    (fun ρ => spqrStateSplitX (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, spqrStateSplitOp, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hroom hblk ρ hb ι spec _ _
  exact (detTB_toBlockExitsTouched (spqrStateSplitFin_detTB (spec := spec) (M := M)
      ℓ Pt (a.eval ρ) hb dst room (oP + la) hroom hw hblk)).mono
    (fun _ _ ⟨⟨_, _, hb0, hw', hbh, hfit, _⟩, _, hR⟩ =>
      ⟨⟨hw', hb0, hbh, hfit⟩, (enc_len (a.eval ρ)) ▸ hR.2.1, hR.2.2⟩)
    (fun _ _ _ => le_rfl)

theorem spqrStateSplitOp_req_le (w ra : Nat) : (spqrStateSplitOp ℓ Pt w).req ra ≤ ra + 7 := by
  show max 2 (ra + 1) ≤ ra + 7; omega

theorem spqrStateSplitOp_len_le (w la : Nat) :
    (spqrStateSplitOp ℓ Pt w).len la ≤
      la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit := by
  show la + 4144 ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit; omega

theorem spqrStateSplitOp_genW_193 {w : Nat} (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (ga : Gen) (la ra La : Nat) (hA : GenW (2 ^ 193) ga la ra La) :
    GenW (2 ^ 193) ((spqrStateSplitOp ℓ Pt w).code ga la) ((spqrStateSplitOp ℓ Pt w).len la)
      ((spqrStateSplitOp ℓ Pt w).req ra)
      ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La) :=
  genW_mono_L (genW_spqrStateSplit hw (hw192.trans (by decide)) ga la ra La hA) (by omega)

@[expose] def atomicSpqrStateSplitTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateSplit => some (spqrStateSplitOp ℓ Pt w)
  | _ => none

private theorem atomicSpqrStateSplitTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicSpqrStateSplitTbl ℓ Pt w o = some io) :
    ∃ heq : o = .spqrStateSplit, heq ▸ io = spqrStateSplitOp ℓ Pt w := by
  cases o with | spqrStateSplit => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicSpqrStateSplitTbl_OK [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    (atomicSpqrStateSplitTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicSpqrStateSplitTbl_supp ℓ Pt w) (spqrStateSplitOp_OK ℓ Pt w B hw)

/-- **`InlineTbl.OKT` for `atomicSpqrStateSplitTbl`**, unconditional for `64 ≤ w`. -/
theorem atomicSpqrStateSplitTbl_OKT [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrStateSplitTbl ℓ Pt w) := by
  intro o io h; cases o with | spqrStateSplit => cases h; exact spqrStateSplitOp_OKT ℓ Pt w B hw | _ => cases h

theorem atomicSpqrStateSplitTbl_covers_spqrStateSplit (w : Nat) :
    (atomicSpqrStateSplitTbl ℓ Pt w).Covers AtomicPureOp.spqrStateSplit :=
  Option.some_ne_none _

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
      have := hs v
      show spqrStateSplitX v ≤
        1600 * (atomicPureOps ℓ Pt).cost .spqrStateSplit + 1600 * s .spqrStateSplit v
      unfold spqrStateSplitX; rw [hcost]; omega)
    (spqrStateSplitOp_req_le ℓ Pt w) (fun la => by show la + 4144 ≤ la + 4221; omega)
    (fun ga la ra La hA => genW_mono_L (genW_spqrStateSplit hw hwN ga la ra La hA) (by omega))

end Table

end Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
