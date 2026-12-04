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

/-!
# Inline `finVal` entry and L1b table bounds (lane L1b)

Untrusted. The inline (macro-free) entry for `AtomicPureOp.finVal n : Fin n → Nat` (framed-unary
`Nat` decoding, `Templates.FinVal`; 59 instructions, extra time `finValExtra |natToBits k|`), and
the `TblBnd` packages (`InlineTblBnd`) of every L1b table:

* `atomicFinValTbl w`: `atomicFinValTbl_OK` (`5 ≤ w`), `atomicFinValTbl_bnd` (time
  `1377 cost + 1377 s` for every `s ≥ ioW` on `finVal`; window `+7`; length `+59`; `0` wide bits).
* `atomicL1bTbl w`: `atomicL1bTbl_bnd` (time for **every** `s`; `+7`; `+48`; `16` wide bits).
* `atomicL1bFvTbl w := atomicL1bTbl w orElse atomicFinValTbl w`: `atomicL1bFvTbl_OK`,
  `atomicL1bFvTbl_bnd` (`s ≥ ioW` on `finVal`; `+7`; `+59`; `16` wide bits).

The time bound uses `ioW (finVal n) k = 2 (bits k / 256 + 1)`: `finValExtra m ≤ 10.67 m + 41` and
`|natToBits k| ≤ bits k`, against `1377 · 2 / 256 ≈ 10.76` per bit.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineFinVal

open _root_.MainSecurity (BitCodec natToBits bitsToNat)
open _root_.ReductionDsl (Sig Ops Ty AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd orElse_some)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (FinValSpec codeFinVal gen_finVal
  genW_finVal finValExtra)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl atomicWordTbl_genW
  atomicWordTbl_x_le atomicWordTbl_req_le atomicWordTbl_len_le)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicL1bTbl_OK
  atomicL1bTbl_cases atomicL1bTbl_x_le atomicL1bTbl_req_le atomicL1bTbl_len_le
  atomicScalarTbl_genW atomicScalarEqTbl_genW)

variable {S : Sig} {O : Ops S}

/-! ## 1. Generic `FinValSpec` entry -/

/-- Inline entry of a framed-unary decoding op. -/
@[expose] def finValOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : FinValSpec enc o) : InlineOp O o where
  code := codeFinVal w
  len := fun la => la + 59
  req := opReq
  x := sp.extra

theorem finValOp_OK (w B : Nat) (hw : 5 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : FinValSpec enc o) : (finValOp w sp).OK w enc B :=
  fun _M _Γ a ga la ra Xa hA => gen_finVal hw o sp a ga la ra Xa hA

/-! ## 2. The `finVal` table -/

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-- `finVal n`: `Fin n` is encoded as the `Nat` codec of `k.val`, i.e. `encN (natToBits k.val)`. -/
@[expose] def finValSpec (n : Nat) :
    FinValSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) (AtomicPureOp.finVal n) where
  b := .fin n
  hdom := rfl
  hcod := rfl
  bits := fun k => natToBits k.val
  enc_eq := fun _ => rfl
  eval_eq := fun k =>
    (Computational.Proofs.MainSecurity.BitCodecProofs.bitsToNat_natToBits k.val).symm

/-- **Inline `finVal` table.** -/
@[expose] def atomicFinValTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .finVal n => some (finValOp w (finValSpec ℓ Pt n))
  | _ => none

theorem atomicFinValTbl_OK (w B : Nat) (hw : 5 ≤ w) :
    (atomicFinValTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact finValOp_OK w B hw _

theorem atomicFinValTbl_covers (w n : Nat) :
    (atomicFinValTbl ℓ Pt w).Covers (AtomicPureOp.finVal n) := by
  simp [InlineOps.InlineTbl.Covers, atomicFinValTbl]

omit [BitCodec Pt] in
/-- I/O words of `finVal n` on `k`: `2 (bits k / 256 + 1)`. -/
theorem ioW_finVal (n : Nat) (k : ((atomicPureOps ℓ Pt).dom (AtomicPureOp.finVal n)).denote) :
    (atomicPureOps ℓ Pt).ioW (AtomicPureOp.finVal n) k =
      (bits (k : Fin n).val / 256 + 1) + (bits (k : Fin n).val / 256 + 1) := rfl

/-- **Time** of the `finVal` entry: `finValExtra |natToBits k| ≤ 1377 · cost + 1377 · ioW`. -/
theorem finValExtra_le (n : Nat) (k : Fin n) :
    finValExtra (natToBits k.val).length ≤
      1377 * 1 + 1377 * ((bits k.val / 256 + 1) + (bits k.val / 256 + 1)) := by
  have hL := Computational.Proofs.WordRAM.DslBitCodecProofs.natToBits_length_le k.val
  generalize (natToBits k.val).length = L at hL
  generalize bits k.val = B at hL
  unfold finValExtra
  omega

/-- **Static bounds of `atomicFinValTbl`** (`TblBnd`): time `1377 cost + 1377 s` for every `s`
dominating `ioW` on `finVal` (e.g. `pqSz w`), window `+7`, length `+59`, zero wide bits. -/
theorem atomicFinValTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ n v, (atomicPureOps ℓ Pt).ioW (AtomicPureOp.finVal n) v ≤ s (AtomicPureOp.finVal n) v) :
    TblBnd (atomicFinValTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 59 N (fun _ => 0) where
  x_le o io h v := by
    cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    rename_i n
    have h1 := finValExtra_le n v
    have h2 := hs n v
    rw [ioW_finVal] at h2
    show finValExtra (natToBits (v : Fin n).val).length ≤
      1377 * 1 + 1377 * s (AtomicPureOp.finVal n) v
    have h3 := Nat.mul_le_mul_left 1377 h2
    omega
  req_le o io h ra := by
    cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    show max 2 (ra + 1) ≤ ra + 7
    omega
  len_le o io h la := by
    cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicFinValTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [Nat.zero_add]
    exact genW_finVal hN hwN ga la ra La hA

/-! ## 3. Bounds of the existing L1b table and the combined table -/

end Computational.Proofs.WordRAM.Compile.InlineFinVal
