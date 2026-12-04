/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroE2E  -- proof-setup: allow-public-import

/-!
# `MacroSpec` for the combined op + sampler macro table `opSampMacros` (`MacroWordSpecSum`)

Untrusted. Transports `MacroWordSpec.wordMacroSpec` (for `opMacros w O idE decE`) to the combined
table `opSampMacros w O X enc dec` (ops `Sum.inl o`, samplers `Sum.inr s`):

* `wordMacroSpecSum`: the same serializer / deserializer / result bits, macro id `enc (.inl o)`;
  `run` / `cost_le` from `opSampMacros_run_op` / `opSampMacros_cost`.
* `macroOpX_sum_eq`: the extra time `macroOpX` is *definitionally* that of `wordMacroSpec` (it only
  depends on the serializer, deserializer, and result bits), so the Kn = 54 honest-slope bound
  `opTableOKHonest_word54` transfers verbatim (`opTableOKHonest_word54Sum`).
* `g5_phaseSum` / `g5_e2eSum`: `MacroE2E.g5_phase` / `g5_e2e` with `E := macroExtCode base
  (wordMacroSpecSum …)` (same statements otherwise).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWordSpecSum

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonest)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth)

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros packBits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction SigCodec
  OpsSizeHonest SampSizeHonest SigIoCapSound Samplers opSampMacros)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.DslBitCodecProofs (SigCodec.Lawful)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_encode looseWordEnc_wordEnc
  wFits_of_valFitsW opSampMacros_run_op opSampMacros_cost)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat (serNoTbl desNoTbl)
open Computational.Proofs.WordRAM.Compile.MacroExt (MacroSpec macroW0 macroOpX macroExtCode)
open Computational.Proofs.WordRAM.Compile.MacroWordSpec (wordMacroSpec LeafIO io_pos SerI.toExt
  DesI.toExt serNoTbl_words_le outW_le)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (OpsShape opX_le_of_shape54_any)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX compXB_exactX exactX_le_honest_run)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA gsuppFiniteAll_fsWordA fsWordA_fits
  wfin wfit)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRed35 compileRed35_time_le_budget
  compileRed35_time_le_ramTime codecRC_phaseOverhead_le_budget ramTime)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54 phase_sum_le codec_const_le
  opTableOKHonest_word54)

variable {S : Sig}

section Inst

variable [SigCodec S] {O : Ops S} {X : Samplers S}

/-- The op decoder of a combined `Sum` id code. -/
@[expose] def decL (dec : Nat → Option (O.Op ⊕ X.Samp)) : Nat → Option O.Op :=
  fun n => match dec n with | some (.inl o) => some o | _ => none

omit [SigCodec S] in
theorem decL_enc (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i) (o : O.Op) : decL dec (enc (.inl o)) = some o := by
  simp [decL, hdec]

/-- **`MacroSpec` for the combined table** `opSampMacros w O X enc dec`, op `o` at id
`enc (.inl o)`. Serializer / deserializer / result bits are those of `wordMacroSpec`. -/
@[expose] def wordMacroSpecSum (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i)
    (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl) (o : O.Op) :
    MacroSpec w (opSampMacros w O X enc dec) sEnc o where
  ImgD := (O.dom o).LooseWordEnc w
  ImgC := (O.cod o).LooseWordEnc w
  ser := SerI.toExt (serNoTbl w (by unfold macroW0 at hw; omega) (O.dom o) (hno o).1)
  des := DesI.toExt (desNoTbl w (by unfold macroW0 at hw; omega) (O.cod o) (hno o).2)
  id := enc (.inl o)
  resBits y := @BitCodec.encode _ ((O.cod o).wordCodec w) y
  cost_le := (opSampMacros_cost w O X enc dec (.inl o) (hdec _)).le
  run x ws hx hl := by
    have h64 : 64 ≤ w := hw
    have hm : max w 1 = w := by omega
    have hf : (O.dom o).WFits w x := wFits_of_valFitsW (by omega) _ x hx
    have h := opSampMacros_run_op w hS O X enc dec o (hdec _) (hno o).1 x ws []
      (by rw [hm]; exact hf) (by rw [hm]; exact hl)
    rw [hm, List.append_nil] at h
    exact h
  img y hy := (wordMacroSpec w hw hS hL (fun o => enc (.inl o)) (decL dec)
    (decL_enc enc dec hdec) hno o).img y hy
  words_le x hx hy := (wordMacroSpec w hw hS hL (fun o => enc (.inl o)) (decL dec)
    (decL_enc enc dec hdec) hno o).words_le x hx hy
  w0_le := hw

/-- The extra time of the combined-table spec is that of `wordMacroSpec` (definitional). -/
theorem macroOpX_sum_eq (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i)
    (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl) (o : O.Op) (x : (O.dom o).denote) :
    macroOpX (wordMacroSpecSum w hw hS hL enc dec hdec hno o) x =
      macroOpX (wordMacroSpec w hw hS hL (fun o => enc (.inl o)) (decL dec)
        (decL_enc enc dec hdec) hno o) x := rfl

end Inst

section Hop

variable [SigCodec S] {O : Ops S} {X : Samplers S}

/-- **The `hop` premise for the combined table**, at slope `kappa54 = 31162`. -/
theorem opTableOKHonest_word54Sum (base : ExtCode O) (hsh : OpsShape O 54) (w : Nat)
    (hw : 64 ≤ w) (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i) :
    OpTableOKHonest
      (macroExtCode base (wordMacroSpecSum w (show macroW0 ≤ w from hw) hS hL enc dec hdec
        hsh.noTbl)).opX kappa54 := by
  intro o ho x
  have h := opTableOKHonest_word54 base hsh w hw hS hL (fun o => enc (.inl o)) (decL dec)
    (decL_enc enc dec hdec) o ho x
  exact (macroOpX_sum_eq w hw hS hL enc dec hdec hsh.noTbl o x).trans_le h

end Hop

section Phase

variable [SigCodec S] {O : Ops S} {X : Samplers S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **One phase** (`MacroE2E.g5_phase` on the combined op + sampler table). -/
theorem g5_phaseSum (hsh : OpsShape O 54) (w : Nat) (hw : 64 ≤ w)
    (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i)
    (base : ExtCode O) (EC : ExtCodeC O I)
    (hSig : SigIoCapSound S) (hO : OpsSizeHonest O) (hSm : SampSizeHonest I.smp)
    (B_A : Nat) (hfin : ∀ g, wfin (I.cod g)) (hfit : ∀ g, wfit (I.cod g)) (c q : Nat)
    (hsc : ∀ s x, (I.smp.sDom s).Fits (runWidth c q (2 * B_A + 1)) x →
      EC.sampX s x ≤ (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B_A + 1))).s s)
    (hqc : ∀ g x, (I.dom g).Fits (runWidth c q (2 * B_A + 1)) x →
      EC.queryX g x ≤ (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B_A + 1))).q g)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hc : cm.cost ≤ c) (hn : cm.nq ≤ c) :
    ∃ X', CompXB (fsWordA w B_A I)
        (macroExtCode base (wordMacroSpecSum w (show macroW0 ≤ w from hw) hS hL enc dec hdec
          hsh.noTbl)) EC cm X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ : Env Γ, Env.Fits W0 ρ →
        X' ρ ≤ compSum (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B_A + 1))) cm :=
  ⟨_, compXB_exactX _ _ EC (gsuppFiniteAll_fsWordA hS w B_A I hfin) cm,
    fun _ hW0 ρ hρ => exactX_le_honest_run _ _ EC hSig hO hSm B_A (fsWordA_fits w B_A I hfit)
      (opTableOKHonest_word54Sum base hsh w hw hS hL enc dec hdec) le_rfl c q hsc hqc cm hc hn
      hW0 ρ hρ⟩

end Phase

section Red

variable [SigCodec S] {O : Ops S} {X : Samplers S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- **G5 end to end on the combined op + sampler table** (`MacroE2E.g5_e2e` with
`E := macroExtCode base (wordMacroSpecSum w … enc dec …)`, macro table
`opSampMacros w O X enc dec`). -/
theorem g5_e2eSum (hsh : OpsShape O 54) (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i)
    (base : ExtCode O) (EC : ExtCodeC O I)
    (hSig : SigIoCapSound S) (hO : OpsSizeHonest O) (hSm : SampSizeHonest I.smp)
    (B_A : Nat) (hfin : ∀ g, wfin (I.cod g)) (hfit : ∀ g, wfit (I.cod g))
    (R : CostedReduction O I G Cd rIn aIn aOut out) (c q : Nat)
    (hcI : R.init.cost ≤ c ∧ R.init.nq ≤ c) (hcS : R.handle.cost ≤ c ∧ R.handle.nq ≤ c)
    (hcF : R.finish.cost ≤ c ∧ R.finish.nq ≤ c)
    (hsc : ∀ s x, (I.smp.sDom s).Fits (runWidth c q (2 * B_A + 1)) x →
      EC.sampX s x ≤ (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B_A + 1))).s s)
    (hqc : ∀ g x, (I.dom g).Fits (runWidth c q (2 * B_A + 1)) x →
      EC.queryX g x ≤ (SiteW.honest (O := O) (I := I) kappa54 (runWidth c q (2 * B_A + 1))).q g)
    (w : Nat) (hw : 64 ≤ w) :
    let E := macroExtCode base (wordMacroSpecSum w (show macroW0 ≤ w from hw) hS hL enc dec hdec
      hsh.noTbl)
    let A := fsWordA w B_A I
    let W₂ := runWidth c q (2 * B_A + 1)
    let xI := compSum (SiteW.honest (O := O) (I := I) kappa54 W₂) R.init
    let xS := compSum (SiteW.honest (O := O) (I := I) kappa54 W₂) R.handle
    let xF := compSum (SiteW.honest (O := O) (I := I) kappa54 W₂) R.finish
    let costBudget := kappa54 * (R.totalCost q + R.ioTotal q W₂)
    (∃ X', CompXB A E EC R.init X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤ xI) ∧
    (∃ X', CompXB A E EC R.handle X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤ xS) ∧
    (∃ X', CompXB A E EC R.finish X' ∧
      ∀ W0, W0 ≤ runWidth c q B_A → ∀ ρ, Env.Fits W0 ρ → X' ρ ≤ xF) ∧
    xI + q * xS + xF ≤ costBudget ∧
    ∀ (cc : CodecCode S) (FB HB dst cC cC0 n : Nat), cc.tD + cc.tS ≤ cC * (n + 1) + cC0 →
      let P := compileRed35 w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)
      P.tInit + q * P.tStep + P.tFin ≤
          36 * costBudget + (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15 ∧
        (2 * cC + 2 * cC0 + 18 ≤ 1024 →
          P.tInit + q * P.tStep + P.tFin ≤ ramTime costBudget q n) := by
  intro E A W₂ xI xS xF costBudget
  have hsum : xI + q * xS + xF ≤ costBudget := phase_sum_le kappa54 W₂ R q
  refine ⟨g5_phaseSum hsh w hw hS hL enc dec hdec base EC hSig hO hSm B_A hfin hfit c q hsc hqc
      R.init hcI.1 hcI.2,
    g5_phaseSum hsh w hw hS hL enc dec hdec base EC hSig hO hSm B_A hfin hfit c q hsc hqc
      R.handle hcS.1 hcS.2,
    g5_phaseSum hsh w hw hS hL enc dec hdec base EC hSig hO hSm B_A hfin hfit c q hsc hqc
      R.finish hcF.1 hcF.2, hsum, ?_⟩
  intro cc FB HB dst cC cC0 n hcc
  have hx : (q + 2) * cC0 + (xI + q * xS + xF) ≤
      1 * costBudget + (2 * cC0) * (q + 1) * (n + 1) + 0 := by
    have := codec_const_le q n cC0
    omega
  have hover := codecRC_phaseOverhead_le_budget w E EC R cc FB HB dst xI xS xF hcc hx
  have hcost : R.totalCost q ≤ costBudget := by
    show R.totalCost q ≤ kappa54 * (R.totalCost q + R.ioTotal q W₂)
    unfold kappa54; omega
  refine ⟨?_, ?_⟩
  · have h := compileRed35_time_le_budget w E EC R _ hover hcost
    simpa only [Nat.add_zero] using h
  · intro hcC
    exact compileRed35_time_le_ramTime w E EC R _ hover hcost (by omega) (by omega) (by omega)

end Red

end Computational.Proofs.WordRAM.Compile.MacroWordSpecSum
