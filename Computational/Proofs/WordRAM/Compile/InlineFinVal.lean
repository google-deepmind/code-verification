/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.FinVal  -- proof-setup: allow-public-import

/-! # Inline `finVal` entry (lane L1b) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineFinVal

open _root_.MainSecurity (BitCodec natToBits Fits RAMMacros RAMProgram)
open _root_.ReductionDsl (Sig Ops Env Expr AtomicPureOp atomicSig atomicPureOps bits)
open Interface (numRegs regHp regFp Repr exprFitsW)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open MacroExt (ExprOK.unaryDet opReq)
open MacroWord.Ser (sEnc)
open Templates.FinVal (FinValSpec codeFinVal finValFin finValFin_length finValFin_detBT4 encN_length genW_finVal finValExtra)
open Touched.Basic (GenOKT genTouched_un InlineOp.OKT InlineTbl.OKT)

variable {S : Sig} {O : Ops S}

@[expose] def finValOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : FinValSpec enc o) : InlineOp O o := ⟨codeFinVal w, (· + 59), opReq, sp.extra⟩

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]
local notation "sE" => @sEnc (atomicSig ℓ Pt) _

@[expose] def atomicFinValTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .finVal n => some (finValOp w (O := atomicPureOps ℓ Pt) (enc := sE)
      ⟨.fin n, rfl, rfl, fun k => natToBits k.val, fun _ => rfl, fun k => (MainSecurity.BitCodecProofs.bitsToNat_natToBits k.val).symm⟩)
  | _ => none

private theorem atomicFinValTbl_both (w B : Nat) (hw : 5 ≤ w) {o : AtomicPureOp}
    {io : InlineOp (atomicPureOps ℓ Pt) o} (h : atomicFinValTbl ℓ Pt w o = some io) :
    io.OK w sE B ∧ InlineOp.OKT w sE B io := by
  cases o with
  | finVal n =>
    cases h
    let sp : FinValSpec (O := atomicPureOps ℓ Pt) sE (.finVal n) :=
      ⟨.fin n, rfl, rfl, fun k => natToBits k.val, fun _ => rfl, fun k => (MainSecurity.BitCodecProofs.bitsToNat_natToBits k.val).symm⟩
    let ex (k : Fin n) := finValExtra (natToBits k.val).length
    have hBody : ∀ {ι} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
        {M : RAMMacros} {Γ} (a : Expr (atomicPureOps ℓ Pt) Γ (.base (.fin n))) (p : RAMProgram numRegs) dst room oF hb (ρ : Env Γ),
        2 ≤ room → RamLib.Spec.BlockAt p oF (finValFin w dst oF) →
        RamSymExec.DetBT4.DetBT4Ex (spec := spec) w M p oF (finValFin w dst oF) _
          (fun c => (c.data.regs regFp + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ex (a.eval ρ))) ∧
            exprFitsW w sE (Expr.op (O := atomicPureOps ℓ Pt) (.finVal n) a) ρ ∧ Repr w sE hb (c.data.regs regHp) c.data.mem (.base (.fin n)) (a.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1))))
          (fun c c' => c'.queries = c.queries ∧ Compose.FinPost w sE .nat hb dst (ex (a.eval ρ)) (a.eval ρ).val c c')
          (ex (a.eval ρ)) (fun c => c.data.regs regHp + ex (a.eval ρ)) :=
      fun {_} {spec} _ _ {M} {_} a p dst room oF hb ρ hrm hblk =>
        (finValFin_detBT4 (spec := spec) (M := M) (natToBits (a.eval ρ).val) hb dst room oF _ hrm hw hblk le_rfl).mono
          (fun _ ⟨h1, hE, hR⟩ => ⟨h1, by rw [MainSecurity.BitCodecProofs.bitsToNat_natToBits]; exact hE.2.1,
            by simpa [encN_length] using (show Fits w (Templates.FinVal.encN (natToBits (a.eval ρ).val)).length from hR.2.1), hR.2.2⟩)
          (fun c _ _ ⟨_, hE, _⟩ ⟨hq, hfp, hhp, hm⟩ => ⟨hq, hfp, hhp.ge, by omega,
            fun _ _ hne => by rw [hm, Function.update_of_ne hne],
            by show _ = _ ∧ _; rw [hm, Function.update_self, MainSecurity.BitCodecProofs.bitsToNat_natToBits]; exact ⟨rfl, hE.2.1⟩⟩)
          le_rfl (fun _ _ _ => by simp only [ex, finValExtra]; omega) le_rfl
    have hOK : (finValOp w sp).OK w sE B := fun M _ a ga la ra Xa ⟨hlA, tA, hbA, okA⟩ => by
      refine ⟨fun _ _ _ => by simp [finValOp, codeFinVal, ExprCompile.codeUn, hlA, finValFin_length],
        fun ρ => tA ρ + ex (a.eval ρ), fun ρ => by have := hbA ρ; simp only [ex, finValOp, FinValSpec.extra, sp, Templates.FinVal.castDomBase, Expr.cost, Nat.mul_add]; omega,
        fun p offs dst room oP hrm hblk => ?_⟩
      simp only [finValOp, opReq] at hrm; simp only [finValOp, codeFinVal, ExprCompile.codeUn] at hblk
      refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) (.finVal n) a) a offs dst room oP la 59 tA (fun ρ => ex (a.eval ρ)) (by omega)
        (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1) fun ρ hb {_} {spec} _ _ => ?_
      obtain ⟨g, hg⟩ := (hBody (spec := spec) (M := M) a p dst room (oP + la) hb ρ (by omega) (hlA offs (dst + 1) oP ▸ hblk.right)).toDetB
      rw [finValFin_length] at hg
      exact ⟨g, hg.mono' (fun _ ⟨⟨_, _, hb0, hw, hbh, hfit, _⟩, hE, hR⟩ => ⟨⟨hw, hb0, hbh, hfit⟩, hE, hR⟩) (fun _ _ _ h => h) le_rfl⟩
    exact ⟨hOK, fun M _ a ga la ra Xa hA => GenOKT.of_genOK (hOK M a ga la ra Xa hA.toGenOK)
      (genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) (.finVal n) a) a (fun _ dst oF => finValFin w dst oF) 59 (fun ρ => ex (a.eval ρ)) hA (by simp)
        (fun _ => by simp only [ex, finValOp, FinValSpec.extra, Templates.FinVal.castDomBase, Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
        fun p _ dst room oP hrf hblk ρ hb {_} {spec} _ _ =>
          (hBody (spec := spec) (M := M) a p dst room (oP + la) hb ρ hrf hblk).toBlockExitsTouched.mono
            (fun _ _ ⟨⟨_, _, hb0, hw, hbh, hfit, _⟩, hE, hR⟩ => ⟨⟨hw, hb0, hbh, hfit⟩, hE, hR⟩) (fun _ _ _ => le_rfl))⟩
  | _ => cases h

theorem atomicFinValTbl_OK (w B : Nat) (hw : 5 ≤ w) : (atomicFinValTbl ℓ Pt w).OK w sE B := fun _ _ h => (atomicFinValTbl_both ℓ Pt w B hw h).1
theorem atomicFinValTbl_OKT (w B : Nat) (hw : 5 ≤ w) : InlineTbl.OKT w sE B (atomicFinValTbl ℓ Pt w) := fun _ _ h => (atomicFinValTbl_both ℓ Pt w B hw h).2
theorem atomicFinValTbl_covers (w n : Nat) : (atomicFinValTbl ℓ Pt w).Covers (.finVal n) := Option.some_ne_none _

theorem finValExtra_le (n : Nat) (k : Fin n) :
    finValExtra (natToBits k.val).length ≤ 1377 * 1 + 1377 * ((bits k.val / 256 + 1) + (bits k.val / 256 + 1)) := by
  have hL := DslBitCodecProofs.natToBits_length_le k.val
  generalize (natToBits k.val).length = L at hL; generalize bits k.val = B at hL; unfold finValExtra; omega

theorem atomicFinValTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ n v, (atomicPureOps ℓ Pt).ioW (.finVal n) v ≤ s (.finVal n) v) :
    TblBnd (atomicFinValTbl ℓ Pt w) (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 59 N (fun _ => 0) :=
  TblBnd.of_entry fun o _ h => by
    cases o with
    | finVal n =>
      cases h
      refine ⟨fun v => ?_, fun ra => by show max 2 (ra + 1) ≤ ra + 7; omega, fun _ => le_rfl,
        fun ga la ra La hA => by rw [Nat.zero_add]; exact genW_finVal hN hwN ga la ra La hA⟩
      have := finValExtra_le n v
      have := Nat.mul_le_mul_left 1377 (show (bits (v : Fin n).val / 256 + 1) + (bits (v : Fin n).val / 256 + 1) ≤ s (.finVal n) v from hs n v)
      show finValExtra (natToBits (v : Fin n).val).length ≤ _; simp only [AtomicPureOp.cost]; omega
    | _ => cases h

end Computational.Proofs.WordRAM.Compile.InlineFinVal
