/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.WrapWhisper -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline `wrapWhisperWire` entry (lane L1c)

Untrusted. Unconditional inline (macro-free) entry for `AtomicPureOp.wrapWhisperWire`
(`if ct.isEmpty then [] else (wireWhisper :: ct).take (32 * (2 * (ℓ / 32) + 26))`,
`cost = 2 * (ℓ / 32) + 28`), valid for **every** `ℓ : Nat` and `16 ≤ w`:

* Since `(wireWhisper :: ct).take (K' + 1) = wireWhisper :: ct.take K'`
  (`K' = 32 * (2 * (ℓ / 32) + 26) - 1 = 64 * (ℓ / 32) + 831`) and any represented input satisfies
  `ct.length < 2 ^ w`, clamping `K'` to `capK w K' = min K' (2 ^ w - 1)` fits a `w`-bit word for
  every `ℓ` and `w` while preserving semantics (`take_capK`).
* `WrapSpec enc o`, `gen_wrap` (`GenOK`, every `M`, every `B`, `16 ≤ w`), `wideSum_wrapFin_small`
  (`≤ 2 * bits C + 2`), `genW_wrap_small`.
* `atomicWrapWhisperTbl ℓ Pt w`: `atomicWrapWhisperTbl_OK` (`16 ≤ w`),
  **unconditional** `atomicWrapWhisperTbl_covers_wrapWhisperWire` (every `ℓ`, `Pt`, `w`), and
  `atomicWrapWhisperTbl_bnd` (`TblBnd` with `1377 cost + 1377 s` for `s ≥ ioW`, window `+7`,
  length `+85`, wide bits `cost` since `2 * bits C + 2 ≤ 2 * (ℓ / 32) + 22 ≤ cost`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineWrapWhisper

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open CryptoVerification.E2E (wireWhisper)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Repr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase wideSum_append_small)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx capK take_capK fits_capK bx_le_io
  det_lift finPost_of_tail sp_setup sp_tail)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xP xA xS xE xF u1 u2 u3 u4 u5)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode tailCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg litCode shape)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.WrapWhisper (proWrap midWrap wrapFin
  proWrap_length wrapFin_length wrap_det)

/-! ## 1. Generic entry -/

section Entries

variable {S : Sig} {O : Ops S}

private theorem repr_cast_base {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b)
    (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by
  cases h; rfl

/-- `o` maps `xs` to `if xs.isEmpty then [] else c8 :: xs.take k`. -/
structure WrapSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  b : S.Base
  c : S.Base
  c8 : BitVec 8
  k : Nat
  bl : S.den b → List (BitVec 8)
  hdom : O.dom o = .base b
  hcod : O.cod o = .base c
  enc_eq : ∀ x, enc b x = BitCodec.encode (bl x)
  eval_eq : ∀ v,
    let xs := bl (castDomBase hdom v)
    enc c (castCodBase hcod (O.eval o v)) =
      BitCodec.encode (if xs.isEmpty then [] else c8 :: xs.take k)

variable {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}

/-- Source length (bytes) of a `WrapSpec` op. -/
@[expose] def WrapSpec.src (sp : WrapSpec enc o) (v : (O.dom o).denote) : Nat :=
  (sp.bl (castDomBase sp.hdom v)).length

@[expose] def codeWrap (w k : Nat) (c8 : BitVec 8) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => wrapFin w (capK w k) c8 dst oF)

/-- **`GenOK` for `codeWrap`** (every `M`, every `B`; `16 ≤ w`). -/
theorem gen_wrap {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (hw : 16 ≤ w)
    (sp : WrapSpec enc o) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeWrap w sp.k sp.c8 ga la) (la + 85) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.src (a.eval ρ))) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeWrap, codeUn, List.length_append, hlA, wrapFin_length],
    fun ρ => tA ρ + bx (sp.src (a.eval ρ)),
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeWrap, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hlenA : (ga offs (dst + 1) oP).length = la := hlA offs (dst + 1) oP
  have hblkF : BlockAt p (oP + la) (wrapFin w (capK w sp.k) sp.c8 dst (oP + la)) :=
    hlenA ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 85
    tA (fun ρ => bx (sp.src (a.eval ρ)))
    (by omega) hAok (fun _ h => h.1) (fun ρ hb {ι} {spec} _ _ => ?_)
  refine det_lift _ _ (fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, hFP, -, hR⟩ := hex
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hFP
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨-, -, hblob⟩ := (repr_cast_base sp.hdom (a.eval ρ) _).mp hR
  rw [sp.enc_eq] at hblob
  have hw0 : 0 < w := by omega
  set xs := sp.bl (castDomBase sp.hdom (a.eval ρ))
  have hsrc : sp.src (a.eval ρ) = xs.length := rfl
  rw [hsrc] at hfit ⊢
  unfold bx at hfit ⊢
  have hd := Nat.div_le_self (9 * xs.length + 9) w
  have hfL10 : Fits w (9 * xs.length + 10) := fits_mono hfit (by omega)
  have htk : xs.take (capK w sp.k) = xs.take sp.k :=
    take_capK xs (by unfold Fits at hfL10; omega)
  obtain ⟨g, hg⟩ := wrap_det (spec := spec) (w := w) (M := M) (p := p) dst (oP + la)
    (capK w sp.k) sp.c8 hblkF fp hp hb (m0 (fp + (dst + 1))) m0 q0 f0 xs hw rfl hblob
    (by omega) hbh hfL10 fits_capK (fits_mono hfit (by omega))
  rw [htk] at hg
  set out := if xs.isEmpty then [] else sp.c8 :: xs.take sp.k
  have hout_le : out.length ≤ xs.length + 1 := by
    dsimp only [out]
    split
    · simp
    · rw [List.length_cons, List.length_take]; omega
  have hev : enc sp.c (castCodBase sp.hcod (O.eval o (a.eval ρ))) = BitCodec.encode out :=
    sp.eval_eq (a.eval ρ)
  refine ⟨g, hg.mono' (fun c hc => hc) (fun c _ hc hT => ?_) (by omega)⟩
  exact finPost_of_tail sp.hcod _ hev (enc_len _) hw0 (by omega) hb0 hbh
    (fits_mono hfit (by omega)) hc hT

end Entries

/-! ## 2. Wide-field accounting -/

section Wide

set_option linter.unusedSimpArgs false

private theorem two_pow_add_ten_gt (x : Nat) : 64 * x + 831 < 2 ^ (x + 10) := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [show x + 1 + 10 = (x + 10) + 1 by omega, Nat.pow_succ]
    omega

theorem bits_capK_wrap_le (w ℓ : Nat) :
    bits (capK w (32 * (2 * (ℓ / 32) + 26) - 1)) ≤ ℓ / 32 + 10 := by
  set C := capK w (32 * (2 * (ℓ / 32) + 26) - 1)
  have hC_le : C ≤ 64 * (ℓ / 32) + 831 := by
    have := Nat.min_le_left (32 * (2 * (ℓ / 32) + 26) - 1) (2 ^ w - 1)
    dsimp only [C, capK]; omega
  have hlt : C < 2 ^ (ℓ / 32 + 10) := lt_of_le_of_lt hC_le (two_pow_add_ten_gt (ℓ / 32))
  unfold bits
  rcases Nat.eq_zero_or_pos C with h0 | hpos
  · rw [h0]; simp
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : C ≠ 0) hlt
    omega

/-- When `1 + 2 * c8.toNat ≤ N` (e.g. `wireWhisper = 2#8` has `5 ≤ 15 ≤ N`), only `.const xS C`
can exceed `N`. -/
theorem wideSum_wrapFin_small {N w C dst o : Nat} {c8 : BitVec 8} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hc8 : 1 + 2 * c8.toNat ≤ N) (hd : dst + 1 ≤ N) (ho : o + 85 ≤ N) :
    wideSum N (wrapFin w C c8 dst o) ≤ 2 * bits C + 2 := by
  have _ := hc8; widesum_auto

theorem finW_wrap_small {N w k : Nat} {c8 : BitVec 8} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hc8 : 1 + 2 * c8.toNat ≤ 15) :
    FinW N (fun _ dst oF => wrapFin w (capK w k) c8 dst oF) 85 2 (2 * bits (capK w k) + 2) := by
  intro _ dst oF hd ho
  exact ⟨wrapFin_length w (capK w k) c8 dst oF,
    wideSum_wrapFin_small hN hwN (by omega) (by omega) ho⟩

theorem genW_wrap_small {N w k : Nat} {c8 : BitVec 8} (hN : 15 ≤ N) (hwN : w ≤ N)
    (hc8 : 1 + 2 * c8.toNat ≤ 15) (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeWrap w k c8 ga la) (la + 85) (opReq ra) (La + (2 * bits (capK w k) + 2)) :=
  genW_un hA (finW_wrap_small hN hwN hc8) le_rfl

end Wide

/-! ## 3. The `wrapWhisperWire` table -/

section Table

variable {S : Sig} {O : Ops S}

/-- Inline entry of a `WrapSpec` op. -/
@[expose] def wrapOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : WrapSpec enc o) : InlineOp O o where
  code := codeWrap w sp.k sp.c8
  len := fun la => la + 85
  req := opReq
  x := fun v => bx (sp.src v)

theorem wrapOp_OK (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : WrapSpec enc o) : (wrapOp w sp).OK w enc B :=
  fun _M _Γ a ga la ra Xa hA => gen_wrap hw sp a ga la ra Xa hA

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def wrapWhisperWireSpec :
    WrapSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _)
      AtomicPureOp.wrapWhisperWire where
  b := .bytes 32
  c := .bytes 32
  c8 := wireWhisper
  k := 32 * (2 * (ℓ / 32) + 26) - 1
  bl := id
  hdom := rfl
  hcod := rfl
  enc_eq := fun _ => rfl
  eval_eq := fun ct => by
    show BitCodec.encode (if ct.isEmpty then []
        else (wireWhisper :: ct).take (32 * (2 * (ℓ / 32) + 26))) =
      BitCodec.encode (if ct.isEmpty then []
        else wireWhisper :: ct.take (32 * (2 * (ℓ / 32) + 26) - 1))
    conv_lhs =>
      rw [show 32 * (2 * (ℓ / 32) + 26) = (32 * (2 * (ℓ / 32) + 26) - 1) + 1 by omega,
        List.take_succ_cons]

/-- **Unconditional inline `wrapWhisperWire` table.** -/
@[expose] def atomicWrapWhisperTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .wrapWhisperWire => some (wrapOp w (wrapWhisperWireSpec ℓ Pt))
  | _ => none

theorem atomicWrapWhisperTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicWrapWhisperTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact wrapOp_OK w B hw _

theorem atomicWrapWhisperTbl_covers_wrapWhisperWire (w : Nat) :
    (atomicWrapWhisperTbl ℓ Pt w).Covers AtomicPureOp.wrapWhisperWire := by
  simp [InlineOps.InlineTbl.Covers, atomicWrapWhisperTbl]

/-- **Static bounds of `atomicWrapWhisperTbl`** (`TblBnd`): time `1377 cost + 1377 s` for every `s`
dominating `ioW` on `wrapWhisperWire`, window `+7`, length `+85`, wide bits `cost` (`2 * bits C + 2
≤ 2 * (ℓ / 32) + 22 ≤ 2 * (ℓ / 32) + 28 = cost`). -/
theorem atomicWrapWhisperTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicWrapWhisperTbl ℓ Pt w o).isSome = true →
      (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicWrapWhisperTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 85 N
      (fun o => (atomicPureOps ℓ Pt).cost o) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o <;> simp only [atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    refine bx_le_io (by show 1 ≤ 2 * (ℓ / 32) + 28; omega) ?_ hs'
    show (v.length + 31) / 32 + 1 ≤ ((v.length + 31) / 32 + 1) + _
    omega
  req_le o io h ra := by
    cases o <;> simp only [atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; show max 2 (ra + 1) ≤ ra + 7; omega
  len_le o io h la := by
    cases o <;> simp only [atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hb := bits_capK_wrap_le w ℓ
    exact genW_mono_L
      (genW_wrap_small hN hwN (by show 1 + 2 * wireWhisper.toNat ≤ 15; decide) ga la ra La hA)
      (by dsimp only [wrapWhisperWireSpec, AtomicPureOp.cost]; omega)

end Table

end Computational.Proofs.WordRAM.Compile.InlineWrapWhisper
