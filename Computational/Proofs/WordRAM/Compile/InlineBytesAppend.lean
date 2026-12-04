/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.AppendLoop -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline clamped byte-string `append` entries (lane L1c)

Untrusted. Inline (macro-free) entries for `bytesAppend8` (`K = 8`) and `bytesAppend16` (`K = 16`),
mapping `(x, y)` to `x ++ y.take K` (`cost = 2`). Each compiles to the operand code followed by
`Templates.AppendLoop.appFin K` (94 instructions, extra time `ax n = 38 n + 77` where `n` is the
total source length `|x| + |y|` in bytes, `16 ≤ w`).

* `AppendSpec enc o`: generic witness (`9 * K < 1024`); `gen_append` (`GenOK`, every `M`, every
  `B`), `wideSum_appFin` (`≤ 36` wide bits for `9 * K < 256`, `≤ 44` for `9 * K < 1024`),
  `genW_append`.
* `atomicBytesAppendTbl ℓ Pt w`: `atomicBytesAppendTbl_OK` (`16 ≤ w`),
  `atomicBytesAppendTbl_covers_bytesAppend8`, `atomicBytesAppendTbl_covers_bytesAppend16`,
  `atomicBytesAppendTbl_bnd`: `TblBnd` with time `1377 cost + 1377 s` for every `s` dominating
  `ioW` on the covered ops, window `+7`, length `+94`, constant `36` wide bits.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBytesAppend

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Repr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase bits_le_ten
  wideSum_append_small)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (castBB det_lift finPost_of_tail sp_setup)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (fits_two_pow_le copyLoop bodyCode
  rdCode wrCode stepCode xW xMask xD xP xA xS xE xB xF u1 u2 u3 u4 u5)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode finCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.AppendLoop (appFin appFin_length app2_det)

/-- Extra time of a clamped `append` entry with `n` total source bytes. -/
@[expose] def ax (n : Nat) : Nat := 38 * n + 77

/-! ## 1. Generic entry -/

section Entries

variable {S : Sig} {O : Ops S}

private theorem repr_cast_bb {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      Repr w enc hb hp mem (.prod (.base b₁) (.base b₂)) (castBB h v) x := by
  cases h; rfl

/-- `o` maps `(x, y)` to `x ++ y.take K` (`9 * K < 1024`). -/
structure AppendSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b₁ : S.Base
  b₂ : S.Base
  c : S.Base
  K : Nat
  hK : 9 * K < 1024
  bl₁ : S.den b₁ → List (BitVec 8)
  bl₂ : S.den b₂ → List (BitVec 8)
  hdom : O.dom o = .prod (.base b₁) (.base b₂)
  hcod : O.cod o = .base c
  enc_eq₁ : ∀ x, enc b₁ x = BitCodec.encode (bl₁ x)
  enc_eq₂ : ∀ x, enc b₂ x = BitCodec.encode (bl₂ x)
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    BitCodec.encode (bl₁ (castBB hdom v).1 ++ (bl₂ (castBB hdom v).2).take K)

variable {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}

/-- Total source length (bytes) of a clamped `append`. -/
@[expose] def AppendSpec.src (sp : AppendSpec enc o) (v : (O.dom o).denote) : Nat :=
  (sp.bl₁ (castBB sp.hdom v).1).length + (sp.bl₂ (castBB sp.hdom v).2).length

@[expose] def codeApp (w K : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => appFin K w dst oF)

/-- **`GenOK` for `append`** (every `B`; `16 ≤ w`). -/
theorem gen_append {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w)
    (sp : AppendSpec enc o) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeApp w sp.K ga la) (la + 94) (opReq ra)
      (fun ρ => Xa ρ + ax (sp.src (a.eval ρ))) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeApp, codeUn, List.length_append, hlA, appFin_length],
    fun ρ => tA ρ + ax (sp.src (a.eval ρ)),
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeApp, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hlenA : (ga offs (dst + 1) oP).length = la := hlA offs (dst + 1) oP
  have hblkF : BlockAt p (oP + la) (appFin sp.K w dst (oP + la)) := hlenA ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 94
    tA (fun ρ => ax (sp.src (a.eval ρ)))
    (by omega) hAok (fun _ h => h.1) (fun ρ hb {ι} {spec} _ _ => ?_)
  refine det_lift _ _ (fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, hFP, -, hR⟩ := hex
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hFP
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨-, -, hvp, ⟨-, -, hbx⟩, -, -, hby⟩ := (repr_cast_bb sp.hdom (a.eval ρ) _).mp hR
  rw [sp.enc_eq₁] at hbx
  rw [sp.enc_eq₂] at hby
  have hw0 : 0 < w := by omega
  set xs := sp.bl₁ (castBB sp.hdom (a.eval ρ)).1 with hxs
  set ys := sp.bl₂ (castBB sp.hdom (a.eval ρ)).2 with hys
  have hsrc : sp.src (a.eval ρ) = xs.length + ys.length := rfl
  rw [hsrc] at hfit ⊢
  unfold ax at hfit ⊢
  have hd := Nat.div_le_self (9 * (xs.length + ys.length)) w
  have hfK : Fits w (9 * sp.K) := fits_two_pow_le hw (by have := sp.hK; norm_num; omega)
  obtain ⟨g, hg⟩ := app2_det (spec := spec) (w := w) (M := M) (p := p) sp.K dst (oP + la) hblkF
    fp hp hb (m0 (fp + (dst + 1))) _ _ m0 q0 f0 xs ys hw rfl rfl rfl hvp hbx hby (by omega) hbh
    (fits_mono hfit (by omega)) hfK (fits_mono hfit (by omega))
  have hmn := Nat.min_le_left ys.length sp.K
  have htk : (ys.take sp.K).length ≤ ys.length := by rw [List.length_take]; omega
  refine ⟨g, hg.mono' (fun c hc => hc) (fun c _ hc hT => ?_) (by omega)⟩
  have hev : enc sp.c (castCodBase sp.hcod (O.eval o (a.eval ρ))) =
      BitCodec.encode (xs ++ ys.take sp.K) := sp.eval_eq (a.eval ρ)
  exact finPost_of_tail sp.hcod _ hev
    (by rw [enc_len]) hw0 (by rw [List.length_append]; omega) hb0 hbh
    (fits_mono hfit (by rw [List.length_append]; omega)) hc hT

end Entries

/-! ## 2. Wide-field accounting -/

section Wide

set_option linter.unusedSimpArgs false

theorem bits_le_eight {v : Nat} (h : v < 256) : bits v ≤ 8 := by
  unfold bits
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : v ≠ 0) (show v < 2 ^ 8 by norm_num; omega)
    omega

/-- `appFin` carries two wide constants (`9 * K` in `proApp` and `appRe`), costing at most
`4 * bits (9 * K) + 4` wide bits. -/
theorem wideSum_appFin_bits {N K w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hd : dst + 1 ≤ N) (ho : o + 94 ≤ N) :
    wideSum N (appFin K w dst o) ≤ 4 * bits (9 * K) + 4 := by widesum_auto

theorem wideSum_appFin {N K w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hK : 9 * K < 1024)
    (hd : dst + 1 ≤ N) (ho : o + 94 ≤ N) :
    wideSum N (appFin K w dst o) ≤ 44 := by
  have h := wideSum_appFin_bits (K := K) hN hwN hd ho
  have b := bits_le_ten hK
  omega

theorem wideSum_appFin_lt256 {N K w dst o : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hK : 9 * K < 256)
    (hd : dst + 1 ≤ N) (ho : o + 94 ≤ N) :
    wideSum N (appFin K w dst o) ≤ 36 := by
  have h := wideSum_appFin_bits (K := K) hN hwN hd ho
  have b := bits_le_eight hK
  omega

theorem finW_append {N w K : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hK : 9 * K < 1024) :
    FinW N (fun _ dst oF => appFin K w dst oF) 94 2 44 := by
  intro _ dst oF hd ho
  exact ⟨appFin_length K w dst oF, wideSum_appFin hN hwN hK (by omega) ho⟩

theorem finW_append_lt256 {N w K : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hK : 9 * K < 256) :
    FinW N (fun _ dst oF => appFin K w dst oF) 94 2 36 := by
  intro _ dst oF hd ho
  exact ⟨appFin_length K w dst oF, wideSum_appFin_lt256 hN hwN hK (by omega) ho⟩

theorem genW_append {N w K : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hK : 9 * K < 1024)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeApp w K ga la) (la + 94) (opReq ra) (La + 44) :=
  genW_un hA (finW_append hN hwN hK) le_rfl

theorem genW_append_lt256 {N w K : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hK : 9 * K < 256)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeApp w K ga la) (la + 94) (opReq ra) (La + 36) :=
  genW_un hA (finW_append_lt256 hN hwN hK) le_rfl

end Wide

/-! ## 3. The clamped byte-append table -/

section Table

variable {S : Sig} {O : Ops S}

/-- Inline entry of a clamped `append`. -/
@[expose] def appOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : AppendSpec enc o) : InlineOp O o where
  code := codeApp w sp.K
  len := fun la => la + 94
  req := opReq
  x := fun v => ax (sp.src v)

theorem appOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : AppendSpec enc o) : (appOp w sp).OK w enc B :=
  fun _M _Γ a ga la ra Xa hA => gen_append hw sp a ga la ra Xa hA

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def bytesAppend8Spec :
    AppendSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _)
      AtomicPureOp.bytesAppend8 where
  b₁ := .bytes 32
  b₂ := .bytes 8
  c := .bytes 32
  K := 8
  hK := by decide
  bl₁ := id
  bl₂ := id
  hdom := rfl
  hcod := rfl
  enc_eq₁ := fun _ => rfl
  enc_eq₂ := fun _ => rfl
  eval_eq := fun v => by
    obtain ⟨x, y⟩ := v
    rfl

@[expose] def bytesAppend16Spec :
    AppendSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _)
      AtomicPureOp.bytesAppend16 where
  b₁ := .bytes 32
  b₂ := .bytes 16
  c := .bytes 32
  K := 16
  hK := by decide
  bl₁ := id
  bl₂ := id
  hdom := rfl
  hcod := rfl
  enc_eq₁ := fun _ => rfl
  enc_eq₂ := fun _ => rfl
  eval_eq := fun v => by
    obtain ⟨x, y⟩ := v
    rfl

/-- **Inline clamped byte-append table** (`bytesAppend8`, `bytesAppend16`). -/
@[expose] def atomicBytesAppendTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .bytesAppend8 => some (appOp w (bytesAppend8Spec ℓ Pt))
  | .bytesAppend16 => some (appOp w (bytesAppend16Spec ℓ Pt))
  | _ => none

theorem atomicBytesAppendTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicBytesAppendTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h
  case bytesAppend8 => subst h; exact appOp_OK w B hw _
  case bytesAppend16 => subst h; exact appOp_OK w B hw _

theorem atomicBytesAppendTbl_covers_bytesAppend8 (w : Nat) :
    (atomicBytesAppendTbl ℓ Pt w).Covers AtomicPureOp.bytesAppend8 := by
  simp [InlineOps.InlineTbl.Covers, atomicBytesAppendTbl]

theorem atomicBytesAppendTbl_covers_bytesAppend16 (w : Nat) :
    (atomicBytesAppendTbl ℓ Pt w).Covers AtomicPureOp.bytesAppend16 := by
  simp [InlineOps.InlineTbl.Covers, atomicBytesAppendTbl]

theorem ax_le_io2 {n₁ n₂ c i s : Nat} (hc : 1 ≤ c)
    (hi : (n₁ + 31) / 32 + 1 + ((n₂ + 31) / 32 + 1) ≤ i) (hs : i ≤ s) :
    ax (n₁ + n₂) ≤ 1377 * c + 1377 * s := by
  unfold ax; omega

/-- **Static bounds of `atomicBytesAppendTbl`** (`TblBnd`): time `1377 cost + 1377 s` for every `s`
dominating `ioW` on `bytesAppend8` / `bytesAppend16`, window `+7`, length `+94`, constant `36`
wide bits (`9 * 16 = 144 < 256`, two `.const` fields of `≤ 18` wide bits each). -/
theorem atomicBytesAppendTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicBytesAppendTbl ℓ Pt w o).isSome = true →
      (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicBytesAppendTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 94 N (fun _ => 36) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o <;> simp only [atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    · -- bytesAppend8
      obtain ⟨x, y⟩ := v
      refine ax_le_io2 (by show 1 ≤ 2; decide) ?_ hs'
      show (x.length + 31) / 32 + 1 + ((y.length + 31) / 32 + 1) ≤
        1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1) + _
      omega
    · -- bytesAppend16
      obtain ⟨x, y⟩ := v
      refine ax_le_io2 (by show 1 ≤ 2; decide) ?_ hs'
      show (x.length + 31) / 32 + 1 + ((y.length + 31) / 32 + 1) ≤
        1 + ((x.length + 31) / 32 + 1) + ((y.length + 31) / 32 + 1) + _
      omega
  req_le o io h ra := by
    cases o <;> simp only [atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; show max 2 (ra + 1) ≤ ra + 7; omega)
  len_le o io h la := by
    cases o <;> simp only [atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; exact le_rfl)
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
    · rw [Nat.add_comm]
      exact genW_append_lt256 hN hwN (by show 9 * 8 < 256; decide) ga la ra La hA
    · rw [Nat.add_comm]
      exact genW_append_lt256 hN hwN (by show 9 * 16 < 256; decide) ga la ra La hA

end Table

end Computational.Proofs.WordRAM.Compile.InlineBytesAppend
