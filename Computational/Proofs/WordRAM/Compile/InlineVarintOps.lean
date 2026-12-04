/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Varint -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline protobuf varint entry (lane L1c)

Untrusted. Inline (macro-free) entry for `pbVarint` (`.nat → pbytes 10`, LEB128). It compiles to
the operand code followed by `Templates.Varint.varFin` (56 instructions, extra time
`vExtra N = 32 N + 23` for the `N`-byte encoding, `16 ≤ w`).

* `VarSpec enc o`: generic witness (operand `.nat`, result encoded as `frameF N (vF n)` with `N`
  the LEB128 length); `gen_varint` (`GenOK`, every `M`, every `B`).
* `pbVarint_facts`, `encode_pbVarint`: the LEB128 bytes of `SignalPqxdh.pbVarint n` are
  `vbyte n j`.
* `atomicVarintTbl ℓ Pt w`: `atomicVarintTbl_OK` (`16 ≤ w`), `atomicVarintTbl_covers_pbVarint`,
  `atomicVarintTbl_bnd`: `TblBnd` with time `1377 cost + 1377 s` for every `s` dominating `ioW`
  on `pbVarint`, window `+7`, length `+56`, constant `22` wide bits.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineVarintOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp AtomicSort atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append
  wideSum_of_smallP wideBits_const FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase bits_le_ten
  wideSum_append_small)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (det_lift finPost_of_tail)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length
  encode_bytes_frameF closeCode)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (wrCode xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vF vExtra varFin varFin_length
  varFin_det openCode cntLoop cbodyCode allocCode emitLoop ebodyCode fieldCode advCode)

/-! ## 1. LEB128 facts -/

section Enc

open CryptoVerification.E2E (ofU8)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8)

private theorem toUInt8_toNat' (n : Nat) : n.toUInt8.toNat = n % 256 := by
  simp [Nat.toUInt8]

theorem vbyte_succ (n j : Nat) : vbyte n (j + 1) = vbyte (n / 128) j := by
  unfold vbyte
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ', ← Nat.pow_succ']

/-- Byte / length facts of the fuelled LEB128 loop. -/
@[expose] def VFacts (l : List UInt8) (n : Nat) : Prop :=
  (∀ j (hj : j < l.length), (l[j]'hj).toNat = vbyte n j) ∧ 1 ≤ l.length ∧
    n / 128 ^ (l.length - 1) < 128 ∧ ∀ i, i + 1 < l.length → 128 ≤ n / 128 ^ i

private theorem vfacts_lt {n : Nat} (h : n < 128) : VFacts [n.toUInt8] n := by
  refine ⟨fun j hj => ?_, by simp, by simpa using h, fun i hi => by simp at hi⟩
  simp only [List.length_cons, List.length_nil] at hj
  obtain rfl : j = 0 := by omega
  simp only [List.getElem_cons_zero, toUInt8_toNat', vbyte, Nat.pow_zero, Nat.div_one,
    Nat.zero_add, Nat.pow_one, Nat.div_eq_of_lt h]
  omega

private theorem pbVarint_go_facts :
    ∀ (f n : Nat), n ≤ f → VFacts (SignalPqxdh.pbVarint.go f n) n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    exact vfacts_lt (by omega)
  | succ f ih =>
    intro n hn
    simp only [SignalPqxdh.pbVarint.go]
    split
    · exact vfacts_lt (by assumption)
    · rename_i hge
      obtain ⟨hb, h1, hN0, hNS⟩ := ih (n / 128) (by omega)
      set l := SignalPqxdh.pbVarint.go f (n / 128)
      have hq : 1 ≤ n / 128 := by omega
      refine ⟨fun j hj => ?_, by simp, ?_, fun i hi => ?_⟩
      · rcases j with _ | j
        · simp only [List.getElem_cons_zero, toUInt8_toNat', vbyte, Nat.pow_zero, Nat.div_one,
            Nat.zero_add, Nat.pow_one]
          omega
        · simp only [List.getElem_cons_succ]
          rw [vbyte_succ]
          exact hb j (by simp only [List.length_cons] at hj; omega)
      · simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
        rw [hk, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        rw [hk] at hN0
        simpa using hN0
      · simp only [List.length_cons] at hi
        rcases i with _ | i
        · simp only [Nat.pow_zero, Nat.div_one]; omega
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          exact hNS i (by omega)

theorem pbVarint_facts (n : Nat) : VFacts (SignalPqxdh.pbVarint n) n :=
  pbVarint_go_facts n n le_rfl

/-- The bit codec of `pbVarint n` is the byte-list frame of the LEB128 bytes `vbyte n j`. -/
theorem encode_pbVarint (n : Nat) :
    BitCodec.encode (SignalPqxdh.pbVarint n) = frameF (SignalPqxdh.pbVarint n).length (vF n) := by
  obtain ⟨hb, -⟩ := pbVarint_facts n
  rw [← encode_ofU8]
  have h := encode_bytes_frameF (ofU8 (SignalPqxdh.pbVarint n)) (vF n) (fun j hj i hi => by
    have hj' : j < (SignalPqxdh.pbVarint n).length := by simpa [ofU8] using hj
    simp only [ofU8, List.getElem_map]
    unfold vF
    rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega, ← hb j hj']
    rfl)
  simpa [ofU8] using h

end Enc

/-! ## 2. Generic varint entry -/

section Generic

variable {S : Sig} {O : Ops S}

/-- Cast `ta.denote → ℕ` along `ta = .nat`. -/
@[expose] def castNat {ta : Ty S} (h : ta = .nat) (v : ta.denote) : Nat := by
  cases h; exact v

/-- Specification witness that `o` maps a number to the byte-list frame of its LEB128 bytes. -/
structure VarSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  c : S.Base
  hdom : O.dom o = .nat
  hcod : O.cod o = .base c
  len : Nat → Nat
  facts : ∀ n, 1 ≤ len n ∧ n / 128 ^ (len n - 1) < 128 ∧ ∀ i, i + 1 < len n → 128 ≤ n / 128 ^ i
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    frameF (len (castNat hdom v)) (vF (castNat hdom v))

/-- Code of `.op o a` for a `VarSpec` op: child into `dst + 1`, then `varFin`. -/
@[expose] def codeVar (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => varFin w dst oF)

private theorem repr_cast_nat {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} (h : ta = .nat) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ (x = castNat h v ∧ Fits w (castNat h v)) := by
  cases h; rfl

/-- **`GenOK` for `codeVar`** (every `B`; needs `16 ≤ w`). -/
theorem gen_varint {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (hw : 16 ≤ w) (o : O.Op) (sp : VarSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeVar w ga la) (la + 56) (opReq ra)
      (fun ρ => Xa ρ + vExtra (sp.len (castNat sp.hdom (a.eval ρ)))) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by
      simp only [codeVar, codeUn, List.length_append, hlA, varFin_length],
    fun ρ => tA ρ + vExtra (sp.len (castNat sp.hdom (a.eval ρ))),
    fun ρ => by
      have hA' := hbA ρ
      simp only [Expr.cost, Nat.mul_add]
      omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom
  simp only [codeVar, codeUn] at hblk
  have hblkA : BlockAt p oP (ga offs (dst + 1) oP) := hblk.left
  have hlenA : (ga offs (dst + 1) oP).length = la := hlA offs (dst + 1) oP
  have hblkF : BlockAt p (oP + la) (varFin w dst (oP + la)) := hlenA ▸ hblk.right
  have hAok := okA p offs (dst + 1) (room - 1) oP (by omega) hblkA
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 56
    tA (fun ρ => vExtra (sp.len (castNat sp.hdom (a.eval ρ))))
    (by omega) hAok (fun _ h => h.1) (fun ρ hb {ι} {spec} _ _ => ?_)
  refine det_lift _ _ (fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, hFP, -, hR⟩ := hex
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hFP
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨hx, hfn⟩ := (repr_cast_nat sp.hdom (a.eval ρ) _).mp hR
  have hw0 : 0 < w := by omega
  obtain ⟨h1, h2, h3⟩ := sp.facts (castNat sp.hdom (a.eval ρ))
  obtain ⟨g, hg⟩ := varFin_det (spec := spec) (w := w) (M := M) (p := p) dst (oP + la) hblkF
    fp hp hb (castNat sp.hdom (a.eval ρ)) (sp.len (castNat sp.hdom (a.eval ρ))) m0 q0 f0 hw hx
    hfn h1 h2 h3 (by omega) hbh hfit
  refine ⟨g, hg.mono' (fun c hc => hc) (fun c _ hc hT => ?_) le_rfl⟩
  have hev := sp.eval_eq (a.eval ρ)
  have hfit' := hfit
  unfold vExtra at hfit' ⊢
  exact finPost_of_tail sp.hcod _ hev (frameF_length _ _) hw0 (by omega) hb0 hbh
    (fits_mono hfit' (by omega)) hc hT

end Generic

/-! ## 3. Wide-field accounting -/

section Wide

set_option linter.unusedSimpArgs false

/-- `varFin` carries one wide constant (`128`): at most `22` wide bits. -/
theorem wideSum_varFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : oF + 56 ≤ N) : wideSum N (varFin w dst oF) ≤ 22 := by widesum_auto

theorem finW_varint {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    FinW N (fun _ dst oF => varFin w dst oF) 56 2 22 := by
  intro _ dst oF hd ho
  exact ⟨varFin_length w dst oF, wideSum_varFin hN hwN (by omega) ho⟩

/-- `GenW N` for `codeVar`. -/
theorem genW_varint {N w : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (ga : Gen) (la ra La : Nat) (hA : GenW N ga la ra La) :
    GenW N (codeVar w ga la) (la + 56) (opReq ra) (La + 22) :=
  genW_un hA (finW_varint hN hwN) le_rfl

end Wide

/-! ## 4. The varint table -/

section Table

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-- Inline entry of a varint op. -/
@[expose] def varOp {S : Sig} {O : Ops S} (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : VarSpec enc o) : InlineOp O o where
  code := codeVar w
  len := fun la => la + 56
  req := opReq
  x := fun v => vExtra (sp.len (castNat sp.hdom v))

theorem varOp_OK {S : Sig} {O : Ops S} (w B : Nat) (hw : 16 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : VarSpec enc o) :
    (varOp w sp).OK w enc B :=
  fun _M _Γ a ga la ra Xa hA => gen_varint hw o sp a ga la ra Xa hA

@[expose] def pbVarintSpec :
    VarSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.pbVarint where
  c := .pbytes 10
  hdom := rfl
  hcod := rfl
  len := fun n => (SignalPqxdh.pbVarint n).length
  facts := fun n => (pbVarint_facts n).2
  eval_eq := fun v => encode_pbVarint v

/-- **Inline varint table.** -/
@[expose] def atomicVarintTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pbVarint => some (varOp w (pbVarintSpec ℓ Pt))
  | _ => none

theorem atomicVarintTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicVarintTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h
  cases o <;> simp only [atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact varOp_OK w B hw _

theorem atomicVarintTbl_covers_pbVarint (w : Nat) :
    (atomicVarintTbl ℓ Pt w).Covers AtomicPureOp.pbVarint := by
  simp [InlineOps.InlineTbl.Covers, atomicVarintTbl]

/-- **Static bounds of `atomicVarintTbl`** (`TblBnd`): time `1377 cost + 1377 s` for every `s`
dominating `ioW` on `pbVarint` (`vExtra N = 32 N + 23` and the result `ioW` part is
`(N + 31) / 32 + 1`), window `+7`, length `+56`, constant `22` wide bits. -/
theorem atomicVarintTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicVarintTbl ℓ Pt w o).isSome = true →
      (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicVarintTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 56 N (fun _ => 22) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o <;> simp only [atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hio : bits v / 256 + 1 + ((SignalPqxdh.pbVarint v).length + 31) / 32 + 1 ≤
        s AtomicPureOp.pbVarint v := hs'
    show 32 * (SignalPqxdh.pbVarint v).length + 23 ≤ 1377 * 10 + 1377 * s _ v
    omega
  req_le o io h ra := by
    cases o <;> simp only [atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; show max 2 (ra + 1) ≤ ra + 7; omega
  len_le o io h la := by
    cases o <;> simp only [atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; exact le_rfl
  genW o io h ga la ra La hA := by
    cases o <;> simp only [atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h
    subst h; rw [Nat.add_comm]; exact genW_varint hN hwN ga la ra La hA

end Table

end Computational.Proofs.WordRAM.Compile.InlineVarintOps
