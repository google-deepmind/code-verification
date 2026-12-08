/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import

/-!
# Touched-address (`OKT`) facade for `InlineEncodeSessionRecord`

Untrusted thin wrapper projecting the unified touched-deterministic specifications
`stage0A_detT` and `stageBC_detT` directly to `encodeSessionRecordFin_exitsTouched`,
`encodeSessionRecordOp_OKT`, and `atomicEncodeSessionRecordTbl_OKT` (`64 ≤ w`, every `B`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram Fits)
open _root_.ReductionDsl (Expr AtomicPureOp atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordFin
  encSRExtra encodeSessionRecordFin_detT encodeSessionRecordOp encodeSessionRecordOp_OK
  atomicEncodeSessionRecordTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched blockExitsTouched_of_det
  genTouched_un InlineOp.OKT InlineTbl.OKT)

/-- **`BlockExitsTouched` for `encodeSessionRecordFin w dst oF` (`4171` instructions).** -/
theorem encodeSessionRecordFin_exitsTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} (ℓ : Nat) (Pt : Type) [BitCodec Pt]
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord).denote)
    (hb dst room oF : Nat) (hroom : 2 ≤ room) (hw : 64 ≤ w)
    (hblk : BlockAt p oF (encodeSessionRecordFin w dst oF)) :
    BlockExitsTouched (spec := spec) w M p oF 4171
      (fun c =>
        (c.data.regs regFp + dst + room ≤ hb ∧ hb ≤ c.data.regs regHp ∧
          Fits w (c.data.regs regHp + encSRExtra ℓ Pt v)) ∧
        Repr w (@sEnc (atomicSig ℓ Pt) _) hb (c.data.regs regHp) c.data.mem
          ((atomicPureOps ℓ Pt).dom AtomicPureOp.encodeSessionRecord) v
          (c.data.mem (c.data.regs regFp + (dst + 1))))
      (fun c => c.data.regs regHp + encSRExtra ℓ Pt v) := by
  intro T c c' hpc ⟨⟨hdr_le, hbh, hfit⟩, hR⟩ hrun
  obtain ⟨_, hDet⟩ := encodeSessionRecordFin_detT (spec := spec) (w := w) (M := M) (p := p) ℓ Pt v
    hb dst room oF (c.data.regs regFp) (c.data.regs regHp) (c.data.regs _) c.queries c.data.mem
    hroom hw hblk hdr_le hbh hfit hR
  exact blockExitsTouched_of_det (B := fun _ => c.data.regs regHp + encSRExtra ℓ Pt v) hDet
    (fun _ hpc_s hs => (hDet.facts hpc_s hs).2.1.2) T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hrun

/-- **`InlineOp.OKT` for `encodeSessionRecordOp ℓ Pt w`** (`64 ≤ w`, every `B`). -/
theorem encodeSessionRecordOp_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (encodeSessionRecordOp ℓ Pt w) := by
  refine InlineOp.OKT.of_OK (encodeSessionRecordOp_OK ℓ Pt w B hw) ?_
  intro M Γ a ga la ra Xa hA
  refine genTouched_un _ a (fun _ dst oF => encodeSessionRecordFin w dst oF) 4171
    (fun ρ => encSRExtra ℓ Pt (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, encodeSessionRecordOp, Nat.mul_add]; omega)
    (fun _ h => h.1) ?_
  intro p offs dst room oP hroom hblk ρ hb ι spec _ _
  refine (encodeSessionRecordFin_exitsTouched ℓ Pt (a.eval ρ) hb dst room (oP + la)
      hroom hw hblk).mono
    (fun _ _ ⟨hFP, _, hR⟩ => by
      obtain ⟨_, _, _, hdr_le, hbh, hfit, _⟩ := hFP
      exact ⟨⟨hdr_le, hbh, hfit⟩, hR⟩)
    (fun _ _ _ => le_rfl)

/-- **`InlineTbl.OKT` for `atomicEncodeSessionRecordTbl ℓ Pt w`** (`64 ≤ w`, every `B`). -/
theorem atomicEncodeSessionRecordTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat)
    (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicEncodeSessionRecordTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicEncodeSessionRecordTbl, reduceCtorEq, Option.some.injEq] at h
  case encodeSessionRecord => subst h; exact encodeSessionRecordOp_OKT ℓ Pt w B hw

end Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord
