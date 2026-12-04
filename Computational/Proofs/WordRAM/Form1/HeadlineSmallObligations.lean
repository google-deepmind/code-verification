/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.NativeCodecsLawfulWires  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PP  -- proof-setup: allow-public-import

/-!
# Form-1 headline assembly: the small decision-independent obligations

Untrusted. Discharges, generically over the macro table `M`, the following conjuncts of
`RAMRedOK` / `RAMRed2OK` (`Specifications/Pqxdh/Security/HeadlineRAM.lean`):

* **Description bits** (§2): `R.descBits ≤ (ramBudget w n T).desc` / `(ramBudget2 …).desc`
  (`= adviceBudget = 2 ^ 64`) for the compiled headline program shapes
  `withKindFuels (compileRedB B w E EC R (codecRC …)) ks` and
  `withKindFuels2 (compileRedB2 B w E EC R (codecRC2PW …)) ksPre ksPost`, re-instantiating the
  `compileCodec(2)_descBits_*` closures of `CodeSizeDepth` / `CodeSizeFuel`.
* **Per-stage times** (§3): the four per-stage time fields of `RAMTwoStageBounded` at
  `ramBudget2 w n T T` from `RAMTwoStageTotalTime R q T` (with `1 ≤ q`, or with `tPre, tPost ≤ T`
  supplied separately: at `q = 0` the total cap says nothing about the handler fuels).
* **Builders** (§4): `RAMTransducerBounded` / `RAMTwoStageBounded` at the headline instantiation
  from the descBits bound, the time facts and the halting chain, for
  each of the seven headline wires.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecLayoutOK CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL ExtW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp compileCodec_descBits_lt_two_pow_64_192 compileCodec_descBits_op_lt_two_pow_64_192 dslRed2Size dslRedSize ramDescH_lt_two_pow_63_192 redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2 Red2Ops compileCodec2_descBits_le_ramDesc_op compileCodec2_descBits_lt_two_pow_64_wTop)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (compileCodec2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (compileRed2B_codecRC2PP_descBits_eq)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW compileRed2B_codecRC2PW_descBits_eq)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawfulWires (RAMTransducerBoundedRest RAMTwoStageBoundedRest ckWire_bounded_iff cpaWire_bounded_iff gdhWire_bounded_iff intWire_bounded_iff mkWire_bounded_iff ramTransducerBounded_iff ramTwoStageBounded_iff shcrWire_bounded_iff sigWire_bounded_iff)
open MainSecurity (BitCodec GameWireCodec LawfulBitCodec OracleRAMTransducer RAMBudget RAMHandleChainHaltsWithin RAMMacros RAMStage1ChainHaltsWithin RAMTransducerBounded RAMTwoStageBounded TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec)
open MainSecurity.RAMBound (RAMKindBudget RAMKindBudget2 RAMTwoStageTotalTime adviceBudget ramBudget ramBudget2)
open ReductionDsl (CostedReduction GameCodec Iface Ops Sig TwoStageCostedReduction Ty)
open SignalPqxdh (QueryBudget Setup primSpec)
open SignalPqxdh.Security.RAM (RAMRed2OK RAMRedOK ckWire cpaWire gdhWire intWire mkWire pqxdhRAMTime pqxdhRAMTimeSplit shcrWire sigWire)

namespace Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations

open OracleComp OracleSpec
open _root_.MainSecurity.RAMBound (RAMTwoStageTotalTime adviceBudget)

/-! ## 2. Description bits within `adviceBudget = 2 ^ 64` -/

section DescBits

open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (compileCodec2)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PP (compileRed2B_codecRC2PP_descBits_eq)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW
  compileRed2B_codecRC2PW_descBits_eq)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtW ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall CodecLayoutOK)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp dslRedSize dslRed2Size redOpW
  compileCodec_descBits_lt_two_pow_64_192 compileCodec_descBits_op_lt_two_pow_64_192
  ramDescH_lt_two_pow_63_192)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2 Red2Ops
  compileCodec2_descBits_lt_two_pow_64_wTop compileCodec2_descBits_le_ramDesc_op)

/-- One-stage: `< 2 ^ 64` gives the `descBits` conjunct at any `ramBudget`. -/
theorem descBits_le_ramBudget_desc {R : OracleRAMTransducer} {w n Tm : Nat}
    (h : R.descBits < 2 ^ 64) : R.descBits ≤ (ramBudget w n Tm).desc := by
  simp only [ramBudget, adviceBudget]
  omega

/-- Two-stage: `< 2 ^ 64` gives the `descBits` conjunct at any `ramBudget2`. -/
theorem descBits_le_ramBudget2_desc {R : TwoStageRAMTransducer} {w n T₁ T₂ : Nat}
    (h : R.descBits < 2 ^ 64) : R.descBits ≤ (ramBudget2 w n T₁ T₂).desc := by
  simp only [ramBudget2, adviceBudget]
  omega

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- The one-stage headline program shape has the code (hence `descBits`) of `compileCodec`:
neither the body multiplier `B` nor the per-kind fuels `ks` change the programs. -/
theorem withKindFuels_compileCodecB_descBits (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (ks : List Nat) :
    (withKindFuels (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)) ks).descBits =
      (compileCodec w E EC R cc FB HB dst xI xS xF).descBits := rfl

/-- **One-stage headline `descBits` conjunct with `.op` literal charges** (`ExtWOp N opW E`,
`redOpW opW R ≤ 2 ^ 60`, `w ≤ 192`). -/
theorem withKindFuels_compileCodecB_descBits_le_op {N w C : Nat} {opW : O.Op → Nat} (B : Nat)
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF : Nat) (ks : List Nat) {cP τ n Tm : Nat}
    (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hC52 : 52 ≤ C)
    (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E)
    (hECL : ExtLC C EC) (hc : CodecSmall cc N) (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533)
    (hLit : redOpW opW R ≤ 2 ^ 60) :
    (withKindFuels (compileRedB B w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)) ks).descBits ≤
      (ramBudget w n Tm).desc := by
  apply descBits_le_ramBudget_desc
  rw [withKindFuels_compileCodecB_descBits]
  exact compileCodec_descBits_op_lt_two_pow_64_192 E EC R cc FB HB dst xI xS xF hN hw hNw hw192
    hC52 hCQ hEW hECW hEL hECL hc hL hcP hs hτ1 hτ hLit

/-- The two-stage headline program shape (per-phase word codecs `codecRC2PW`, per-kind fuels) has
the code (hence `descBits`) of `compileCodec2 … cc …` when all six phase codecs have `cc`'s code. -/
theorem withKindFuels2_compileRed2B_PW_descBits (B w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {cc ccI ccP ccC ccR ccO ccF : CodecCode S}
    (hI : SameCode cc ccI) (hP : SameCode cc ccP) (hC : SameCode cc ccC) (hR : SameCode cc ccR)
    (hO : SameCode cc ccO) (hF : SameCode cc ccF)
    (FB HB dst xI xP xC xR xO xF Kw : Nat) (ksPre ksPost : List Nat) :
    (withKindFuels2 (compileRed2B B w E EC R
        (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw))
        ksPre ksPost).descBits =
      (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits := by
  show (compileRed2B B w E EC R
      (codecRC2PW w E EC R ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF Kw)).descBits = _
  rw [← compileRed2B_codecRC2PW_descBits_eq,
    ← compileRed2B_codecRC2PP_descBits_eq B w E EC R hI hP hC hR hO hF FB HB dst xI xP xC xR xO xF
      xI xP xC xR xO xF]
  rfl

end DescBits

/-! ## 3. Per-stage time fields from the 1x total two-stage cap -/

section StageTimes

/-- Per-stage fields from the total cap, given the two handler fuels separately (any `q`). -/
theorem stageTimes_of_totalTime {R : TwoStageRAMTransducer} {q Tm : Nat}
    (h : RAMTwoStageTotalTime R q Tm) (hPre : R.tPre ≤ Tm) (hPost : R.tPost ≤ Tm) :
    R.tPre ≤ Tm ∧ R.tInit + q * R.tPre + R.tCD ≤ Tm ∧
      R.tPost ≤ Tm ∧ R.tRes + q * R.tPost + R.tFin ≤ Tm := by
  unfold RAMTwoStageTotalTime at h
  have h1 : q * R.tPre ≤ q * max R.tPre R.tPost := Nat.mul_le_mul_left q (le_max_left _ _)
  have h2 : q * R.tPost ≤ q * max R.tPre R.tPost := Nat.mul_le_mul_left q (le_max_right _ _)
  omega

/-- At `1 ≤ q` the total cap bounds both handler fuels. -/
theorem handlerFuels_le_of_totalTime {R : TwoStageRAMTransducer} {q Tm : Nat}
    (h : RAMTwoStageTotalTime R q Tm) (hq : 1 ≤ q) : R.tPre ≤ Tm ∧ R.tPost ≤ Tm := by
  unfold RAMTwoStageTotalTime at h
  have h1 : max R.tPre R.tPost ≤ q * max R.tPre R.tPost := by
    calc max R.tPre R.tPost = 1 * max R.tPre R.tPost := (Nat.one_mul _).symm
      _ ≤ q * max R.tPre R.tPost := Nat.mul_le_mul_right _ hq
  have h2 := le_max_left R.tPre R.tPost
  have h3 := le_max_right R.tPre R.tPost
  omega

/-- **Per-stage fields of `RAMTwoStageBounded` at `ramBudget2 w n T T`** from the total cap, given
the handler fuels separately (any `q`). -/
theorem ramBudget2_stageTimes_of_totalTime' {R : TwoStageRAMTransducer} {q w n Tm : Nat}
    (h : RAMTwoStageTotalTime R q Tm) (hPre : R.tPre ≤ Tm) (hPost : R.tPost ≤ Tm) :
    R.tPre ≤ (ramBudget2 w n Tm Tm).steps₁ ∧
      R.tInit + q * R.tPre + R.tCD ≤ (ramBudget2 w n Tm Tm).steps₁ ∧
      R.tPost ≤ (ramBudget2 w n Tm Tm).steps₂ ∧
      R.tRes + q * R.tPost + R.tFin ≤ (ramBudget2 w n Tm Tm).steps₂ := by
  simp only [ramBudget2]
  exact stageTimes_of_totalTime h hPre hPost

end StageTimes

/-! ## 4. Builders at the headline instantiation -/

section Builders

/-- `RAMTransducerBoundedRest` at the headline query cap from the remaining three resource facts
and the halting chain. -/
theorem ramTransducerBoundedRest_false_of {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (wire : TransducerWireSpec G W_chal T In aIn aOut Out) (R : OracleRAMTransducer)
    (M : RAMMacros) (q : Nat) (B : RAMBudget) (hD : R.descBits ≤ B.desc)
    (hS : R.tStep ≤ B.steps) (hT : R.tInit + q * R.tStep + R.tFin ≤ B.steps)
    (hC : RAMHandleChainHaltsWithin wire R B.w M q B.n_in B.space) :
    RAMTransducerBoundedRest wire R M q B :=
  ⟨hD, hS, hT, hC⟩

/-- `RAMTwoStageBoundedRest` at the headline instantiation (`ramBudget2 w n T T`, both stages at
fuel `q`) from `descBits < 2 ^ 64`, the total cap, the two
handler fuels and the halting chain (any `q`). -/
theorem ramTwoStageBoundedRest_false_of' {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (wire : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (M : RAMMacros) (q w n Tm : Nat)
    (hD : R.descBits < 2 ^ 64) (hTot : RAMTwoStageTotalTime R q Tm)
    (hPre : R.tPre ≤ Tm) (hPost : R.tPost ≤ Tm)
    (hC : RAMStage1ChainHaltsWithin wire R w M q q n (ramBudget2 w n Tm Tm).space) :
    RAMTwoStageBoundedRest wire R M q q
      (ramBudget2 w n Tm Tm) := by
  obtain ⟨t1, t2, t3, t4⟩ := ramBudget2_stageTimes_of_totalTime' (w := w) (n := n) hTot hPre hPost
  exact ⟨descBits_le_ramBudget2_desc hD, t1, t2, t3, t4, hC⟩

end Builders

/-! ## 5. Headline-shaped corollaries (`RAMRedOK` / `RAMRed2OK`, kind budget as hypothesis) -/

section HeadlineShaped

open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_prim_domain lawful_prim_sigma)

variable {ι ιT : Type} {G : OracleSpec ι} {T : OracleSpec ιT}

/-- **`RAMRedOK` from its non-decision-independent inputs**: lawful challenger codecs, the uniform
time facts, `descBits < 2 ^ 64`, the halting chain and the per-kind budget. -/
theorem ramRedOK_of {ιW : Type} {W : OracleSpec ιW} {In Out : Type}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n q_off : Nat) (counts : Fin 2 → Nat)
    (wire : TransducerWireSpec G W T In Unit Bool Out) (R : OracleRAMTransducer)
    (hLD : LawfulBitCodec W.Domain) (hLS : LawfulBitCodec (Σ q : W.Domain, W.Range q))
    (hD : R.descBits < 2 ^ 64) (hS : R.tStep ≤ pqxdhRAMTime S b n)
    (hT : R.tInit + b.q_total * R.tStep + R.tFin ≤ pqxdhRAMTime S b n)
    (hC : RAMHandleChainHaltsWithin wire R w MainSecurity.RAMMacros.none b.q_total n
      (ramBudget w n (pqxdhRAMTime S b n)).space)
    (hK : RAMKindBudget R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)) :
    RAMRedOK S b w n q_off counts wire R :=
  ⟨(ramTransducerBounded_iff hLD hLS.canon wire R _ _ _).2
    (ramTransducerBoundedRest_false_of wire R _ _ _ (descBits_le_ramBudget_desc hD) hS hT hC), hK⟩

/-- **`RAMRed2OK` from its non-decision-independent inputs** (any `q_total`, handler fuels given
separately): `descBits < 2 ^ 64`, the 1x total cap, the halting chain and the per-kind budget. -/
theorem ramRed2OK_of' {In₁ Ch In₂ Out : Type}
    (S : Setup) (b : QueryBudget) (w n q_off : Nat) (counts : Fin 2 → Nat)
    (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (hD : R.descBits < 2 ^ 64)
    (hTot : RAMTwoStageTotalTime R b.q_total (pqxdhRAMTime S b n))
    (hPre : R.tPre ≤ pqxdhRAMTime S b n) (hPost : R.tPost ≤ pqxdhRAMTime S b n)
    (hC : RAMStage1ChainHaltsWithin wire R w MainSecurity.RAMMacros.none b.q_total b.q_total n
      (ramBudget2 w n (pqxdhRAMTime S b n) (pqxdhRAMTime S b n)).space)
    (hK : RAMKindBudget2 R w n 2 counts (pqxdhRAMTimeSplit S b q_off n)) :
    RAMRed2OK S b w n q_off counts wire R :=
  ⟨(ramTwoStageBounded_iff lawful_prim_domain lawful_prim_sigma.canon lawful_prim_domain
      lawful_prim_sigma.canon wire R _ _ _ _).2
    (ramTwoStageBoundedRest_false_of' wire R _ _ w n _ hD hTot hPre hPost hC), hTot, hK⟩

end HeadlineShaped

end Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
