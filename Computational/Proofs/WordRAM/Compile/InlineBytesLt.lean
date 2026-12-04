/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BytesLt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `bytesLtOp` entry (lane L1e)

Untrusted. Inline (macro-free) entry for `AtomicPureOp.bytesLtOp m n` (lexicographic `<` on byte
lists, `LibsignalSpqrV1.bytesLt`). The op compiles to the operand code followed by
`Templates.BytesLt.ltFin` (85 instructions, extra time `ltExtra x y = 63 ltIters x y + 23`,
`16 ≤ w`).

* `gen_bytesLt`: `GenOK`; `finW_bytesLt` / `genW_bytesLt`: `44` wide bits (constants `511`, `512`).
* `atomicBytesLtTbl ℓ Pt w`: `atomicBytesLtTbl_OK` (`16 ≤ w`), `atomicBytesLtTbl_covers`,
  `atomicBytesLtTbl_bnd`: `TblBnd` with time `1377 cost + 1377 s` for every `s ≥ ioW` on
  `bytesLtOp`, window `+7`, length `+85`, constant `44` wide bits.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBytesLt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP
  wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (bits_le_ten wideSum_append_small)
open Computational.Proofs.WordRAM.Compile.Templates.BytesLt (ltFin ltFin_length ltExtra ltFin_det
  ansV ltOpen ltLoop ltClose lbody selX midCode mskCode cmpCode stepS ltIters ltIters_le_left
  ltIters_le_right)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (rdCode xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5)

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-! ## 1. Code and `GenOK` -/

/-- Code of `.op (bytesLtOp m n) a`: child into `dst + 1`, then `ltFin`. -/
@[expose] def codeLt (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => ltFin w dst oF)

/-- Extra time of the entry on operand `v`. -/
@[expose] def ltX (m n : ℕ+) (v : ((atomicPureOps ℓ Pt).dom (AtomicPureOp.bytesLtOp m n)).denote) :
    Nat :=
  ltExtra v.1 v.2

/-- **`GenOK` for `codeLt`** (every `B`; needs `16 ≤ w`). -/
theorem gen_bytesLt {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 16 ≤ w)
    (m n : ℕ+) (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom (.bytesLtOp m n)))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOK w M (@sEnc (atomicSig ℓ Pt) _) B (codeLt w ga la) (la + 85) (opReq ra)
      (fun ρ => Xa ρ + ltX ℓ Pt m n (a.eval ρ))
      (Expr.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.bytesLtOp m n) a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeLt, codeUn, List.length_append, hlA, ltFin_length],
    fun ρ => tA ρ + ltX ℓ Pt m n (a.eval ρ),
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeLt, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hlenA : (ga offs (dst + 1) oP).length = la := hlA offs (dst + 1) oP
  have hblkF : BlockAt p (oP + la) (ltFin w dst (oP + la)) := hlenA ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.bytesLtOp m n) a) a
    offs dst room oP la 85
    tA (fun ρ => ltX ℓ Pt m n (a.eval ρ))
    (by omega) hAok (fun _ h => h.1) (fun ρ hb_base {ι} {spec} _ _ => ?_)
  obtain ⟨g, hg⟩ := ltFin_det (spec := spec) (w := w) (M := M) (p := p)
    (a.eval ρ).1 (a.eval ρ).2 hb_base dst room (oP + la) (by omega) hw hblkF
  refine ⟨g, hg.mono' (fun c ⟨hFP, _, hR⟩ => ?_)
    (fun c _ ⟨hFP, _, _⟩ hpost => ⟨hpost.1, ?_⟩) le_rfl⟩
  · obtain ⟨_, _, hb0, hw', hbh, hfit, _⟩ := hFP
    obtain ⟨_, hbx, hx2, ⟨_, _, hBx⟩, ⟨_, _, hBy⟩⟩ := hR
    exact ⟨⟨hw', hb0, hbh, hfit⟩, hbx, hx2, hBx, hBy⟩
  · obtain ⟨_, hfp, hhp, hmem⟩ := hpost
    refine ⟨hfp, by rw [hhp], by rw [hhp]; omega, fun x hx hne => ?_, ?_⟩
    · rw [hmem, Function.update_of_ne hne]
    · show _ = _
      rw [hmem, Function.update_self]
      rfl

/-! ## 2. Wide-field accounting -/

set_option linter.unusedSimpArgs false in
theorem sp_ltTail {N dst oF : Nat} (hN : 15 ≤ N) (hd : dst ≤ N) (ho : oF + 85 ≤ N) :
    SmallP N ([RAMInstr.const xS 0] ++ (ltLoop (oF + 19) ++ ltClose dst)) := by smallp_auto

theorem wideSum_ltFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : oF + 85 ≤ N) : wideSum N (ltFin w dst oF) ≤ 44 := by widesum_auto

theorem finW_bytesLt {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => ltFin w dst oF) 85 2 44 := by
  intro _ dst oF hd ho
  exact ⟨ltFin_length w dst oF, wideSum_ltFin hN hwN (by omega) ho⟩

/-- `GenW N` for `codeLt` (`44` wide bits added to the child's `La`). -/
theorem genW_bytesLt {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeLt w ga la) (la + 85) (opReq ra) (La + 44) :=
  genW_un hA (finW_bytesLt hN hwN) le_rfl

/-! ## 3. The table -/

/-- Inline entry of `bytesLtOp m n`. -/
@[expose] def bytesLtOpI (w : Nat) (m n : ℕ+) :
    InlineOp (atomicPureOps ℓ Pt) (AtomicPureOp.bytesLtOp m n) where
  code := codeLt w
  len := fun la => la + 85
  req := opReq
  x := ltX ℓ Pt m n

/-- **Inline `bytesLt` table.** -/
@[expose] def atomicBytesLtTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesLtOp m n => some (bytesLtOpI ℓ Pt w m n)
  | _ => none

theorem atomicBytesLtTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicBytesLtTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact fun _M _Γ a ga la ra Xa hA => gen_bytesLt ℓ Pt hw _ _ a ga la ra Xa hA

omit [BitCodec Pt] in
theorem atomicBytesLtTbl_covers (w : Nat) (m n : ℕ+) :
    (atomicBytesLtTbl ℓ Pt w).Covers (AtomicPureOp.bytesLtOp m n) := by
  simp [InlineOps.InlineTbl.Covers, atomicBytesLtTbl]

omit [BitCodec Pt] in
theorem ioW_bytesLt (m n : ℕ+)
    (v : ((atomicPureOps ℓ Pt).dom (AtomicPureOp.bytesLtOp m n)).denote) :
    (atomicPureOps ℓ Pt).ioW (AtomicPureOp.bytesLtOp m n) v =
      (1 + ((v.1.length + 31) / 32 + 1) + ((v.2.length + 31) / 32 + 1)) + 1 := rfl

omit [BitCodec Pt] in
/-- **Time** of the entry: `ltExtra x y ≤ 1377 · cost + 1377 · ioW` (in fact `≤ 1377 · ioW`). -/
theorem ltX_le (m n : ℕ+)
    (v : ((atomicPureOps ℓ Pt).dom (AtomicPureOp.bytesLtOp m n)).denote) :
    ltX ℓ Pt m n v ≤ 1377 * (atomicPureOps ℓ Pt).cost (AtomicPureOp.bytesLtOp m n) +
      1377 * (atomicPureOps ℓ Pt).ioW (AtomicPureOp.bytesLtOp m n) v := by
  rw [ioW_bytesLt]
  have hK := ltIters_le_left v.1 v.2
  have hK' := ltIters_le_right v.1 v.2
  unfold ltX ltExtra
  generalize ltIters v.1 v.2 = K at hK hK'
  generalize v.1.length = L at hK
  generalize v.2.length = L' at hK'
  generalize (atomicPureOps ℓ Pt).cost (AtomicPureOp.bytesLtOp m n) = C
  omega

omit [BitCodec Pt] in
/-- **Static bounds of `atomicBytesLtTbl`** (`TblBnd`): time `1377 cost + 1377 s` for every
`s ≥ ioW` on `bytesLtOp`, window `+7`, length `+85`, constant `44` wide bits. -/
theorem atomicBytesLtTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ m n v, (atomicPureOps ℓ Pt).ioW (AtomicPureOp.bytesLtOp m n) v ≤
      s (AtomicPureOp.bytesLtOp m n) v) :
    TblBnd (atomicBytesLtTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 85 N (fun _ => 44) where
  x_le o io h v := by
    cases o <;> simp only [atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    rename_i m n
    have h1 := ltX_le ℓ Pt m n v
    have h2 := Nat.mul_le_mul_left 1377 (hs m n v)
    show ltX ℓ Pt m n v ≤ _
    omega
  req_le o io h ra := by
    cases o <;> simp only [atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    show max 2 (ra + 1) ≤ ra + 7
    omega
  len_le o io h la := by
    cases o <;> simp only [atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [Nat.add_comm]
    exact genW_bytesLt hN hwN ga la ra La hA

end Computational.Proofs.WordRAM.Compile.InlineBytesLt
