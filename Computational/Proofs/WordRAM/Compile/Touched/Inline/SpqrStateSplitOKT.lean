/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrParse -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOut -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: unconditional `OKT` for `.spqrStateSplit` (SR-04)

Untrusted, strictly additive. Chains `AutoTouchedMacroSpqrParse.spqrParseBlock_postTouched`
(`1573` instrs) with `AutoTouchedMacroSpqrOut.spqrSplitOut_exitsTouched` (`2571` instrs) to upgrade
`spqrStateSplitOp_OK` to `InlineOp.OKT` / `InlineTbl.OKT` unconditionally for `64 ≤ w`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateSplitOKT

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram Fits)
open _root_.ReductionDsl (Expr atomicSig)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase spqrParseBlock
  spqrParseBlock_length)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut (spqrSplitOut)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (spqrStateSplitFin spqrStateSplitX
  spqrStateSplitOp spqrStateSplitOp_OK atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched InlineOp.OKT
  InlineOp.OKT.of_OK InlineTbl.OKT genTouched_un)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  BlockPostTouched.mono BlockPostTouched.seq1 BlockPostTouched.len_eq
  BlockPostTouched.toBlockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrParse
  (spqrParseBlock_postTouched)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOut
  (spqrSplitOut_exitsTouched)

private theorem spqrStateSplitFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (bs : Bytes) (hb_base dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (spqrStateSplitFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 4144
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb_base ∧ 0 < hb_base ∧
          hb_base ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + spqrStateSplitX bs)) ∧
        BlobAt w c.data.mem hb_base (c.data.regs regHp)
          (c.data.mem (c.data.regs regFp + (dst + 1))) (BitCodec.encode bs))
      (fun c => c.data.regs regHp + spqrStateSplitX bs) := by
  have hbP : BlockAt p oF (spqrParseBlock w dst oF) := hblk.left
  have hbOut : BlockAt p (oF + 1573) (spqrSplitOut rHpBase w dst (oF + 1573)) := by
    have hlen : (spqrParseBlock w dst oF).length = 1573 := spqrParseBlock_length w dst oF
    exact (congrArg (fun k => BlockAt p (oF + k) (spqrSplitOut rHpBase w dst (oF + 1573)))
      hlen).mp hblk.right
  intro T c0 c' hpc0 ⟨⟨hdr, _, hbh, hfit⟩, hBlob⟩ hc'
  let q0 := c0.queries; let fp := c0.data.regs regFp; let hp := c0.data.regs regHp
  let m0 := c0.data.mem; let x := m0 (fp + (dst + 1)); let B := hp + spqrStateSplitX bs
  have sP : BlockPostTouched (spec := spec) w M p oF 1573
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') (fun _ => B) :=
    (spqrParseBlock_postTouched (spec := spec) (M := M) (fp := fp) (q0 := q0) dst oF hbP hw
      (by omega) hBlob (fits_mono hfit (by unfold spqrStateSplitX; omega))).mono
      (fun _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ => by dsimp only [B, spqrStateSplitX]; omega)
  have sOut : BlockPostTouched (spec := spec) w M p (oF + 1573) 2571
      (fun c => c.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c)
      (fun _ _ => True) (fun _ => B) := fun T1 c1 c2 hpc1 h1 hc2 => by
    obtain ⟨hpc2, ht⟩ := spqrSplitOut_exitsTouched (spec := spec) (M := M) bs hb_base dst
      (oF + 1573) fp hp x q0 m0 hw hbOut (by omega) hbh hBlob hfit T1 c1 c2 hpc1 h1 hc2
    exact ⟨hpc2, trivial, ht⟩
  exact (((sP.seq1 sOut).len_eq (len' := 4144) rfl).toBlockExitsTouched) T c0 c' hpc0
    ⟨rfl, rfl, rfl, by show m0 (fp + dst + 1) = m0 (fp + (dst + 1)); rw [Nat.add_assoc],
     fun _ _ => rfl⟩ hc'

/-- **SR-04: `InlineOp.OKT` for `.spqrStateSplit`**, unconditional for `64 ≤ w`. -/
theorem spqrStateSplitOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat)
    (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrStateSplitOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (spqrStateSplitOp_OK ℓ Pt w B hw) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => spqrStateSplitFin w dst oF) 4144
    (fun ρ => spqrStateSplitX (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, spqrStateSplitOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  exact (spqrStateSplitFin_exitsTouched (spec := spec) (M := M) (a.eval ρ) hb dst room
    (oP + la) hroom hw hblk).mono
    (fun _ _ ⟨hFP, _, hR⟩ => by
      obtain ⟨_, _, hb0, hw', hbh, hfit, _⟩ := hFP
      exact ⟨⟨hw', hb0, hbh, hfit⟩, hR.2.2⟩)
    (fun _ _ _ => le_rfl)

/-- **`InlineTbl.OKT` for `atomicSpqrStateSplitTbl`**, unconditional for `64 ≤ w`. -/
theorem atomicSpqrStateSplitTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat)
    (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrStateSplitTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSpqrStateSplitTbl, reduceCtorEq, Option.some.injEq] at h
  case spqrStateSplit =>
    subst h
    exact spqrStateSplitOp_OKT ℓ Pt w B hw

end Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateSplitOKT
