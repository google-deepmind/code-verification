/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Varint -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

/-!
# Inline protobuf varint entry (lane L1c)

Untrusted. Macro-free inline entry for `pbVarint` (`.nat → pbytes 10`, LEB128, `varFin` 56
instructions, `vExtra N = 32 N + 23`, `16 ≤ w`), exporting both `OK` and `OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineVarintOps

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (regHp regFp Repr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeUn)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (FinW GenW genW_un)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroExt (ExprOK.unaryDet opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (castCodBase)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (det_lift finPost_of_tail)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length
  encode_bytes_frameF)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xF)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte vF vExtra varFin varFin_length
  varFin_det varFin_exitsTouched)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (GenOKT GenOKT.of_genOK genTouched_un
  InlineOp.OKT InlineTbl.OKT)

/-! ## 1. LEB128 facts -/

section Enc

open CryptoVerification.E2E (ofU8)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8)

theorem vbyte_succ (n j : Nat) : vbyte n (j + 1) = vbyte (n / 128) j :=
  (Templates.Varint.vbyte_succ n j).symm

@[expose] def VFacts (l : List UInt8) (n : Nat) : Prop :=
  (∀ j (hj : j < l.length), (l[j]'hj).toNat = vbyte n j) ∧ 1 ≤ l.length ∧
    n / 128 ^ (l.length - 1) < 128 ∧ ∀ i, i + 1 < l.length → 128 ≤ n / 128 ^ i

private theorem vfacts_lt {n : Nat} (h : n < 128) : VFacts [n.toUInt8] n :=
  ⟨fun j hj => by
    obtain rfl : j = 0 := by simp at hj; omega
    simp [Nat.toUInt8, vbyte, Nat.div_eq_of_lt h]; omega,
   by simp, by simpa using h, fun _ hi => by simp at hi⟩

private theorem pbVarint_go_facts : ∀ (f n : Nat), n ≤ f → VFacts (SignalPqxdh.pbVarint.go f n) n
  | 0, n, hn => by
    obtain rfl : n = 0 := by omega
    simpa [SignalPqxdh.pbVarint.go] using vfacts_lt (by decide : 0 < 128)
  | f + 1, n, hn => by
    simp only [SignalPqxdh.pbVarint.go]; split
    · exact vfacts_lt (by assumption)
    · obtain ⟨hb, h1, hN0, hNS⟩ := pbVarint_go_facts f (n / 128) (by omega)
      set l := SignalPqxdh.pbVarint.go f (n / 128)
      refine ⟨fun j hj => ?_, by simp, ?_, fun i hi => ?_⟩
      · rcases j with _ | j
        · simp [Nat.toUInt8, vbyte]; omega
        · simp only [List.getElem_cons_succ, vbyte_succ]; exact hb j (by simp at hj; omega)
      · obtain ⟨k, hk⟩ : ∃ k, l.length = k + 1 := ⟨l.length - 1, by omega⟩
        simp only [List.length_cons, Nat.add_sub_cancel, hk, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        simpa [hk] using hN0
      · rcases i with _ | i
        · simp; omega
        · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact hNS i (by simp at hi; omega)

theorem pbVarint_facts (n : Nat) : VFacts (SignalPqxdh.pbVarint n) n := pbVarint_go_facts n n le_rfl

theorem encode_pbVarint (n : Nat) :
    BitCodec.encode (SignalPqxdh.pbVarint n) = frameF (SignalPqxdh.pbVarint n).length (vF n) := by
  obtain ⟨hb, -⟩ := pbVarint_facts n; rw [← encode_ofU8]
  simpa [ofU8] using encode_bytes_frameF (ofU8 (SignalPqxdh.pbVarint n)) (vF n) fun j hj i hi => by
    have hj' : j < (SignalPqxdh.pbVarint n).length := by simpa [ofU8] using hj
    simp only [ofU8, List.getElem_map, vF, show (8 * j + i) / 8 = j by omega,
      show (8 * j + i) % 8 = i by omega, ← hb j hj']; rfl

end Enc

/-! ## 2. Generic varint entry, wide-field accounting & table -/

section Generic

variable {S : Sig} {O : Ops S}

@[expose] def castNat {ta : Ty S} (h : ta = .nat) (v : ta.denote) : Nat := by cases h; exact v

structure VarSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  c : S.Base
  hdom : O.dom o = .nat
  hcod : O.cod o = .base c
  len : Nat → Nat
  facts : ∀ n, 1 ≤ len n ∧ n / 128 ^ (len n - 1) < 128 ∧ ∀ i, i + 1 < len n → 128 ≤ n / 128 ^ i
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    frameF (len (castNat hdom v)) (vF (castNat hdom v))

@[expose] def codeVar (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => varFin w dst oF)

private theorem repr_cast_nat {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} (h : ta = .nat) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ (x = castNat h v ∧ Fits w (castNat h v)) := by cases h; rfl

private theorem gen_varint {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (hw : 16 ≤ w) (o : O.Op) (sp : VarSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (codeVar w ga la) (la + 56) (opReq ra)
      (fun ρ => Xa ρ + vExtra (sp.len (castNat sp.hdom (a.eval ρ)))) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  refine ⟨fun offs dst oP => by simp only [codeVar, codeUn, List.length_append, hlA, varFin_length],
    fun ρ => tA ρ + vExtra (sp.len (castNat sp.hdom (a.eval ρ))),
    fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
    fun p offs dst room oP hroom hblk => ?_⟩
  simp only [opReq] at hroom; simp only [codeVar, codeUn] at hblk
  refine ExprOK.unaryDet (Expr.op o a) a offs dst room oP la 56 tA
    (fun ρ => vExtra (sp.len (castNat sp.hdom (a.eval ρ)))) (by omega)
    (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
    (fun ρ hb {ι} {spec} _ _ => det_lift _ _ fun q0 fp hp m0 f0 hex => ?_)
  obtain ⟨c0, ⟨hq0, hfp0, hhp0, hm0, -⟩, ⟨_, _, hb0, hdr, hbh, hfit, _⟩, -, hR⟩ := hex
  simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
  obtain ⟨hx, hfn⟩ := (repr_cast_nat sp.hdom (a.eval ρ) _).mp hR
  obtain ⟨h1, h2, h3⟩ := sp.facts (castNat sp.hdom (a.eval ρ))
  obtain ⟨g, hg⟩ := varFin_det (spec := spec) (w := w) (M := M) (p := p) dst (oP + la)
    (hlA offs (dst + 1) oP ▸ hblk.right) fp hp hb (castNat sp.hdom (a.eval ρ))
    (sp.len (castNat sp.hdom (a.eval ρ))) m0 q0 f0 hw hx hfn h1 h2 h3 (by omega) hbh hfit
  have hfit' := hfit; unfold vExtra at hfit'
  exact ⟨g, hg.mono' (fun _ hc => hc) (fun c _ hc hT =>
    finPost_of_tail sp.hcod _ (sp.eval_eq (a.eval ρ)) (frameF_length _ _) (by omega)
      (by unfold vExtra; omega) hb0 hbh (fits_mono hfit' (by omega)) hc hT) le_rfl⟩

private theorem gen_varint_OKT {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)} (hw : 16 ≤ w) (o : O.Op)
    (sp : VarSpec enc o) (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) :
    GenOKT w M enc B (codeVar w ga la) (la + 56) (opReq ra)
      (fun ρ => Xa ρ + vExtra (sp.len (castNat sp.hdom (a.eval ρ)))) (Expr.op o a) :=
  GenOKT.of_genOK (gen_varint hw o sp a ga la ra Xa hA.toGenOK)
    (genTouched_un (Expr.op o a) a (fun _ dst oF => varFin w dst oF) 56
      (fun ρ => vExtra (sp.len (castNat sp.hdom (a.eval ρ)))) hA le_rfl
      (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
      fun p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨⟨_, _, _, hdr, hbh, hfit, _⟩, _, hR⟩ hc' =>
        let ⟨hx, hfn⟩ := (repr_cast_nat sp.hdom (a.eval ρ) _).mp hR
        let ⟨h1, h2, h3⟩ := sp.facts (castNat sp.hdom (a.eval ρ))
        varFin_exitsTouched (spec := spec) (M := M) dst (oP + la) hblk (c.data.regs regFp)
          (c.data.regs regHp) hb (castNat sp.hdom (a.eval ρ)) (sp.len (castNat sp.hdom (a.eval ρ)))
          c.data.mem c.queries (c.data.regs xF) hw hx hfn h1 h2 h3 (by omega) hbh hfit T c c' hpc
          ⟨rfl, rfl, rfl, rfl, rfl⟩ hc')

@[expose] def varOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : VarSpec enc o) : InlineOp O o where
  code := codeVar w; len := fun la => la + 56; req := opReq
  x := fun v => vExtra (sp.len (castNat sp.hdom v))

end Generic

section Table

set_option linter.unusedSimpArgs false in
private theorem wideSum_varFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : oF + 56 ≤ N) : wideSum N (varFin w dst oF) ≤ 22 := by widesum_auto

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def pbVarintSpec :
    VarSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) AtomicPureOp.pbVarint where
  c := .pbytes 10; hdom := rfl; hcod := rfl
  len := fun n => (SignalPqxdh.pbVarint n).length
  facts := fun n => (pbVarint_facts n).2; eval_eq := fun v => encode_pbVarint v

@[expose] def atomicVarintTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pbVarint => some (varOp w (pbVarintSpec ℓ Pt))
  | _ => none

theorem atomicVarintTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicVarintTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B := by
  intro o io h; cases o with
  | pbVarint => cases h; exact fun _ _ a ga la ra Xa hA => gen_varint hw _ _ a ga la ra Xa hA
  | _ => cases h

theorem atomicVarintTbl_OKT (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicVarintTbl ℓ Pt w) := by
  intro o io h; cases o with
  | pbVarint => cases h; exact fun _ _ a ga la ra Xa hA => gen_varint_OKT hw _ _ a ga la ra Xa hA
  | _ => cases h

theorem atomicVarintTbl_covers_pbVarint (w : Nat) :
    (atomicVarintTbl ℓ Pt w).Covers AtomicPureOp.pbVarint :=
  Option.some_ne_none _

theorem atomicVarintTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicVarintTbl ℓ Pt w o).isSome = true →
      (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicVarintTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 56 N (fun _ => 22) where
  x_le o io h v := by
    have hs' := hs o v (by rw [h]; rfl)
    cases o with
    | pbVarint =>
      cases h
      have hio : bits v / 256 + 1 + ((SignalPqxdh.pbVarint v).length + 31) / 32 + 1 ≤
          s AtomicPureOp.pbVarint v := hs'
      show 32 * (SignalPqxdh.pbVarint v).length + 23 ≤ 1377 * 10 + 1377 * s _ v; omega
    | _ => cases h
  req_le o io h ra := by
    cases o with | pbVarint => cases h; show max 2 (ra + 1) ≤ ra + 7; omega | _ => cases h
  len_le o io h la := by
    cases o with | pbVarint => cases h; exact le_rfl | _ => cases h
  genW o io h ga la ra La hA := by
    cases o with
    | pbVarint =>
      cases h; rw [Nat.add_comm]
      exact genW_un hA (fun _ dst oF hd ho => ⟨varFin_length w dst oF, wideSum_varFin hN hwN (by omega) ho⟩) le_rfl
    | _ => cases h

end Table

end Computational.Proofs.WordRAM.Compile.InlineVarintOps
