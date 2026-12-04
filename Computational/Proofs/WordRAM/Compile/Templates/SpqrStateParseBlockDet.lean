/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePotStep -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePost -- proof-setup: allow-public-import

/-!
# Top-level `spqrParseBlock_det` (`SpqrStateParseBlockDet`, lane L1)

Untrusted. Sequences `spqrPrologue_det` (`606` instrs, `≤ 8678` steps), `spqrLoop_det` (`871` instrs,
bounded via `spqrLoop_steps_le`), and `spqrPostCheck_det` (`96` instrs, `≤ 305` steps) into the
complete `1573`-instruction `DetB` specification `spqrParseBlock_det` within `spqrParseTimeBound bs`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseBlockDet

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (loopT)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SpqrMState spqrMInit
  spqrMMeasure spqrMRunAux spqrMDecode SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase spqrV1ListCost
  validMsgTiers_len SpqrMInv spqrMInit_inv spqrMRunAux_fuel_irrel spqrMacroRem
  spqrMacroIter spqrPrologue spqrLoop spqrPostCheck spqrParseBlock spqrPrologue_length
  spqrLoop_length spqrPostCheck_length SpqrStateInv)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet (SpqrCoreOrErr
  spqrErrInv_of_err)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue (spqrPrologue_det)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet (spqrBodyStepBoundLocal
  SpqrLoopStateInv spqrLoop_det)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePotStep (spqrBodyStepBound
  spqrLoop_steps_le)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePost (SpqrErrInvLocal
  SpqrCoreOrErrLocal spqrPostCheck_det)

section ParseBlockDet

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Total step bound of `spqrParseBlock` on input `bs` (with `50 * bs.length` byte slope). -/
@[expose] def spqrParseTimeBound50 (bs : Bytes) : Nat :=
  50 * bs.length + 50000 -
  match spqrMDecode bs with
  | some st => spqrV1ListCost st
  | none => 0

private theorem bodyStepBoundLocal_eq :
    spqrBodyStepBoundLocal = spqrBodyStepBound := rfl

private theorem coreOrErrLocal_of_loopState {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {c : RAMCfg numRegs}
    (h : SpqrLoopStateInv w fp hp x topEnd q0 m0 s c) :
    SpqrCoreOrErrLocal w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem := by
  obtain ⟨hinv, _, _, _, _, hce, _⟩ := h
  unfold SpqrCoreOrErrLocal
  by_cases herr : s.err = 0
  · rw [ite_eq_left herr]
    unfold SpqrCoreOrErr at hce
    rwa [ite_eq_left herr] at hce
  · rw [ite_eq_right herr]
    have he := spqrErrInv_of_err hinv herr hce
    exact
      { queries_eq := he.queries_eq
        reg_hp     := he.reg_hp
        hp_dyn_lo  := he.hp_dyn_lo
        hp_dyn_hi  := he.hp_dyn_hi
        reg_w      := he.reg_w
        reg_mask   := he.reg_mask
        reg_end    := he.reg_end
        reg_pos    := he.reg_pos
        reg_depth  := he.reg_depth
        reg_mode   := he.reg_mode
        reg_shift  := he.reg_shift
        mem_low    := he.mem_low
        err_slot   := he.err_slot
        top_slot   := he.top_slot
        fp_slot    := he.fp_slot }

/-- Complete `DetB` specification of `spqrParseBlock w dst o` (`1,573` instructions,
`≤ spqrParseTimeBound bs` steps). -/
theorem spqrParseBlock_det (dst o : Nat) (hb : BlockAt p o (spqrParseBlock w dst o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    ∃ g, DetB (spec := spec) w M p o 1573
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      g
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c')
      (spqrParseTimeBound50 bs) := by
  have hb' : BlockAt p o ((spqrPrologue w dst o ++ spqrLoop (o + 606)) ++
      spqrPostCheck (o + 1477)) := by
    simpa only [spqrParseBlock, List.append_assoc] using hb
  have hbPL : BlockAt p o (spqrPrologue w dst o ++ spqrLoop (o + 606)) := hb'.left
  have hbPost : BlockAt p (o + 1477) (spqrPostCheck (o + 1477)) := by
    have hlen : (spqrPrologue w dst o ++ spqrLoop (o + 606)).length = 1477 := by
      simp [spqrPrologue_length, spqrLoop_length]
    exact (congrArg (fun k => BlockAt p (o + k) (spqrPostCheck (o + 1477))) hlen).mp hb'.right
  have hbPro : BlockAt p o (spqrPrologue w dst o) := hbPL.left
  have hbLp : BlockAt p (o + 606) (spqrLoop (o + 606)) := by
    have hlen : (spqrPrologue w dst o).length = 606 := spqrPrologue_length w dst o
    exact (congrArg (fun k => BlockAt p (o + k) (spqrLoop (o + 606))) hlen).mp hbPL.right
  obtain ⟨gPro, dPro⟩ := spqrPrologue_det (spec := spec) (M := M) dst o hbPro hw hfp hBlob hfit
  obtain ⟨gLp, dLp⟩ := spqrLoop_det (spec := spec) (M := M) (o + 606) hbLp hw hBlob hfit
  set s0 := spqrMInit bs.length
  set K := spqrMacroRem bs bs.length s0
  set sf := spqrMRunAux bs bs.length (6 * bs.length) s0
  have hsf_inv : SpqrMInv bs.length sf :=
    (spqrMRunAux_fuel_irrel bs bs.length (6 * bs.length) (6 * bs.length) s0
      (spqrMInit_inv bs.length)
      (by simp [s0, spqrMInit, spqrMMeasure])
      (by simp [s0, spqrMInit, spqrMMeasure])).2.1
  have hsf_end : ¬ (sf.pos < sf.curEnd ∨ 0 < sf.msgDepth) :=
    (spqrMRunAux_fuel_irrel bs bs.length (6 * bs.length) (6 * bs.length) s0
      (spqrMInit_inv bs.length)
      (by simp [s0, spqrMInit, spqrMMeasure])
      (by simp [s0, spqrMInit, spqrMMeasure])).2.2
  have hsf_md0 : sf.msgDepth = 0 := by omega
  have hsf_ce : sf.curEnd = bs.length := by
    have hms : sf.msgStk = [] :=
      List.eq_nil_of_length_eq_zero
        (by rw [validMsgTiers_len hsf_inv.tiers_ok]; exact hsf_md0)
    have hord := hsf_inv.ends_ord
    rw [hms] at hord
    exact hord
  have hsf_pos : sf.pos = bs.length := by
    have hle := hsf_inv.pos_le
    omega
  obtain ⟨gPost, dPost⟩ := spqrPostCheck_det (spec := spec) (M := M) (o + 1477) hbPost
    fp hp x q0 m0 bs sf rfl hsf_inv hsf_pos hsf_md0 hw hfit
  have dPL := det_seq dPro dLp (fun _ _ _ h => h)
  have dAll := det_seq dPL dPost (fun _ _ _ ⟨_, hL, _, _⟩ => coreOrErrLocal_of_loopState hL)
  have hsteps_lp := spqrLoop_steps_le (w := w) bs hw
  dsimp only at hsteps_lp
  rw [← bodyStepBoundLocal_eq] at hsteps_lp
  change loopT (fun k =>
      spqrBodyStepBoundLocal w bs (spqrMacroIter bs bs.length (K - (k + 1)) s0)) K +
    (match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0) ≤
    50 * bs.length + 1140 at hsteps_lp
  have htot : (8678 + loopT (fun k =>
        spqrBodyStepBoundLocal w bs (spqrMacroIter bs bs.length (K - (k + 1)) s0)) K) + 305 ≤
      spqrParseTimeBound50 bs := by
    unfold spqrParseTimeBound50
    generalize (match spqrMDecode bs with | some st => spqrV1ListCost st | none => 0) = lc at hsteps_lp ⊢
    omega
  exact ⟨_, dAll.mono' (fun _ h => h) (fun _ _ _ h => h.2) htot⟩

end ParseBlockDet

end Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseBlockDet
