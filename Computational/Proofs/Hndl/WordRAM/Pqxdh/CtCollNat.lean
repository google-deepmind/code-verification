/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase  -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.PqMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Universal Native Word-RAM `ctColl` Adversary (`CtCollNat`)

Untrusted, proof-side only (`std3` axioms only). Constructs and compiles a single-phase native
macro-free word-RAM adversary `ctCollNat w hw : SignalPqxdh.Hndl.KemIndCcaAdv` (`q_dec = 0`,
`q_prim = 1`) using `w`-bit `.rand` draws (`pqBaseSampFn w hw`) that is `evalDist`-identical to
`hndlCtCollSpecAdv`:

1. **8-line DSL program `ctCollC` & re-sampled `ctCollNat w hw` (§1):**
   `ctCollNat_bounded` (`q_dec = 0`, `q_prim = 1` on all inputs) and `kemIndCca_ctCollNat_eq`
   (`KemIndCca P (ctCollNat w hw) = KemIndCca P hndlCtCollSpecAdv` via `ReSampDist.eval_reSampC`).
2. **Single-phase native word-RAM compilation (§2):**
   Compiles `reSampC (pqBaseSampFn w hw) ctCollC` with `PqPhaseCodec.natInitPC` (`kemInLay`,
   `boolSer`), `pqEMF w`, and `pqECNatKemCca w hw (2 ^ 17)` directly into a native `RAMProgram`
   running in `≤ 2 ^ 26` steps and `≤ 2 ^ 24` description bits (`ctCollNat_nativeRAMWithin`),
   closing `kemIndCca_hndlCtCollSpecAdv_le_inSec`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CtCollNat

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMInstr RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWordWindow ShortAnsAt TargetRAMWithin ansBudgetSum
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase packBits ramLoad ramProgramBits ramRunHaltsAt
  ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt routeUnifAssoc supportAnsAt wordsFor)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp Comp Env Expr Iface PB PTag Ty
  UniformSamplerTag bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes PrimBaseSpec Primitives isPrimQuery primBaseImpl primImpl primSpec
  sampleBytes32 sampleCoins32 sampleKemKeyGen word256ToBytes)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget ramWireMin)
open _root_.SignalPqxdh.Hndl (InSecKemIndCca KemIndCca KemIndCcaAdv KemIndCcaNativeRAMWithin
  kemCcaAnsBudget kemCcaSpec kemIndCcaExp)
open Computational.Proofs.Hndl.Glue.GameEquivBase (hndlCtCollSpecAdv kemCcaAdvPqxdhToSpec)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (ctCollAdv embedUnifTo primChalQ)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (le_inSecKemIndCca pqKemCcaAnsBridge
  pqKemCcaIface pqKemCcaQuerySer pqChalAnsBudget_eq_kemCca shortAnsNonemptyAt_kemCcaSpec)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.DhRespSer (kemInLay kemInLay_layConst
  kemInLay_layEnc kemInLay_layMaxK kemInLay_layOK kemInLay_laySlope kemInLay_noList
  kemInLay_phaseDesLen kemIn_valFitsW_of_fits layW_kemIn)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (CanonKemCcaTag kemIndCcaNativeRAMWithin_mono
  pqECNatKemCca pqKemCcaWireSecW pqKemCca_reSamp_queryCodeOKOn)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bool)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (compilePhase_caps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compilePhase_caps_op compOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase compilePhase_length
  phaseFuel phaseProg phaseOK_of_genOKC ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (asmCompileComp_okOn_on)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred compSize numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_extL pqEMF_extOKOn_opB
  pqEMF_extWOp_K pqMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (compReq_pqECNatReSamp_le_nodes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp_extLC
  pqECNatReSamp_extWC pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq primBaseImpl_inl)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOK_where_halts_queries
  ramPhaseHaltsAt_wireIso shortAnsAt_wireIso_iff supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (ramPhaseHaltsAt_of_where
  supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt
  ramRunHaltsAt_of_supportAnsAt)
open Computational.Proofs.WordRAM.Link.PqxdhLink1Witness (isQueryBoundP_routeUnifAssoc
  shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natInitPC natInitPC_size_wide)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatWidthAt natDesSerOK_init_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolSer boolSer_bits)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer_len_le flatSer_time_le sp_flatSer)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)

/-! ## §1. DSL `ctCollC`, Native `ctCollNat`, Query Bounds, & Exact `KemIndCca` Equality -/

/-- DSL input type `(pk, (ctStar, ssStar))` for `KemIndCca` challenge triples. -/
@[expose, reducible] def kemInT : Ty pqAtomicSig :=
  .prod (PB 1568) (.prod (PB 1568) (PB 32))

/-- Straight-line 1-query DSL adversary for `ctColl` over `pqKemCcaIface`. -/
@[expose] def ctCollC : Comp pqAtomicOps pqKemCcaIface [kemInT] (.prod .bool .unit) :=
  .bind (.sample (I := pqKemCcaIface) (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit) <|
  .bind (.query (I := pqKemCcaIface) (Sum.inl (Sum.inl PTag.kemEncaps))
    (.pair (.fst (.var (.succ .zero)))
      (.op (O := pqAtomicOps) AtomicPureOp.bv256ToPbytes32 (.var .zero)))) <|
  .caseOpt (.var .zero)
    (.bind (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit) (.ret (.pair (.var .zero) .unit)))
    (.ite (.op (O := pqAtomicOps) (AtomicPureOp.pbytesEq 1568 1568)
        (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ (.succ (.succ .zero))))))))
      (.ret (.pair (.op (O := pqAtomicOps) (AtomicPureOp.pbytesEq 32 32)
        (.pair (.fst (.var .zero)) (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))) .unit))
      (.bind (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit) (.ret (.pair (.var .zero) .unit))))

/-- `w`-bit re-sampled `ctColl` DSL program. -/
@[expose] def ctCollCR (w : ℕ) (hw : RAMWordWindow w) :
    Comp pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w (by have := hw.1; omega)))
      [kemInT] (.prod .bool .unit) :=
  reSampC (pqBaseSampFn w (by have := hw.1; omega)) ctCollC

/-- Wire-level `ctColl` computation on `unifSpec + (primSpec + kemCcaSpec)`. -/
@[expose] def ctCollNatG (w : ℕ) (hw : RAMWordWindow w) (x : Bytes × Bytes × Bytes) :
    OracleComp (unifSpec + (primSpec + kemCcaSpec)) Bool :=
  let ws := (pqKemCcaWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hw.1; omega))
  letI := ws.domCodec
  letI := ws.pairCodec
  Prod.fst <$> simulateQ ws.wireIso.impl (wireEval (ctCollCR w hw) (.cons x .nil))

/-- Universal native `w`-bit word-RAM `KemIndCcaAdv` for KEM ciphertext collision (`q_dec = 0`,
`q_prim = 1`). -/
@[expose] def ctCollNat (w : ℕ) (hw : RAMWordWindow w) : KemIndCcaAdv where
  run pk ct ss := simulateQ (routeUnifAssoc primSpec kemCcaSpec) (ctCollNatG w hw (pk, ct, ss))
  q_dec := 0
  q_prim := 1

private theorem simulateQ_comp_eq {ι₁ ι₂ ι₃ : Type}
    {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂} {spec₃ : OracleSpec ι₃}
    (impl₂ : QueryImpl spec₂ (OracleComp spec₃)) (impl₁ : QueryImpl spec₁ (OracleComp spec₂))
    {α : Type} (oa : OracleComp spec₁ α) :
    simulateQ impl₂ (simulateQ impl₁ oa) = simulateQ (impl₂ ∘ₛ impl₁) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, ih]
      rfl

private theorem isQueryBoundP_simulateQ_wireIso_sample {w : ℕ} (hw : 0 < w)
    {P : (unifSpec + (primSpec + kemCcaSpec)).Domain → Prop} [DecidablePred P]
    (hCoin : ∀ u, ¬ P (.inl u)) {α : Type} (mx : ProbComp α) :
    let ws := (pqKemCcaWireSecW tightWidths).reSamp (pqBaseSampFn w hw)
    letI := ws.domCodec
    letI := ws.pairCodec
    IsQueryBoundP
      (simulateQ ws.wireIso.impl
        (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.wireCoins
          (reSampI pqKemCcaIface (pqBaseSampFn w hw))) mx))
      P 0 := by
  intro ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  induction mx using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure]
      exact isQueryBoundP_pure _ _ _
  | query_bind u k ih =>
      simp only [simulateQ_query_bind,
        Computational.Proofs.WordRAM.Compile.Interface.wireCoins]
      change IsQueryBoundP (simulateQ ws.wireIso.impl
        (liftM (OracleSpec.query (spec := unifSpec + wireSpec (reSampI pqKemCcaIface (pqBaseSampFn w hw)))
          (Sum.inl u))) >>= _) P 0
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
        WireIso.impl_inl]
      refine (isQueryBoundP_bind (m := 0) (n := 0) ?_ fun v _ => ih v).mono (by omega)
      change IsQueryBoundP
        (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec)) (Sum.inl u))) P 0
      rw [isQueryBoundP_query_iff]
      exact fun h => absurd h (hCoin u)

private theorem isQueryBoundP_ctCollNatG {w : ℕ} (hw : RAMWordWindow w)
    {P : (unifSpec + (primSpec + kemCcaSpec)).Domain → Prop} [DecidablePred P]
    (hCoin : ∀ u, ¬ P (.inl u))
    {nQ : ℕ}
    (hQ : ∀ pk c, P (.inr (.inl (.kemEncaps pk c))) → 0 < nQ)
    (x : Bytes × Bytes × Bytes) :
    IsQueryBoundP (ctCollNatG w hw x) P nQ := by
  have hw0 : 0 < w := by have := hw.1; omega
  let f := pqBaseSampFn w hw0
  let ws := (pqKemCcaWireSecW tightWidths).reSamp f
  let _ := ws.domCodec
  let _ := ws.pairCodec
  let cStep3 : Comp pqAtomicOps (reSampI pqKemCcaIface f)
      [pqKemCcaIface.cod (Sum.inl (Sum.inl PTag.kemEncaps)), _root_.ReductionDsl.BV256, kemInT]
      (.prod .bool .unit) :=
    reSampC f (.caseOpt (.var .zero)
      (.bind (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit) (.ret (.pair (.var .zero) .unit)))
      (.ite (.op (O := pqAtomicOps) (AtomicPureOp.pbytesEq 1568 1568)
          (.pair (.snd (.var .zero)) (.fst (.snd (.var (.succ (.succ (.succ .zero))))))))
        (.ret (.pair (.op (O := pqAtomicOps) (AtomicPureOp.pbytesEq 32 32)
          (.pair (.fst (.var .zero)) (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))) .unit))
        (.bind (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit) (.ret (.pair (.var .zero) .unit)))))
  let cStep2 : Comp pqAtomicOps (reSampI pqKemCcaIface f)
      [_root_.ReductionDsl.BV256, kemInT] (.prod .bool .unit) :=
    .bind (reSampC f (.query (I := pqKemCcaIface) (Sum.inl (Sum.inl PTag.kemEncaps))
      (show Expr pqAtomicOps [_root_.ReductionDsl.BV256, kemInT] (.prod (PB 1568) (PB 32)) from
        .pair (.fst (.var (.succ .zero)))
          (.op (O := pqAtomicOps) AtomicPureOp.bv256ToPbytes32 (.var .zero))))) cStep3
  unfold ctCollNatG
  rw [isQueryBoundP_map_iff]
  change IsQueryBoundP (simulateQ ws.wireIso.impl
    (wireEval (reSampC f (.sample (I := pqKemCcaIface) (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit))
        (.cons (t := kemInT) x .nil) >>=
      fun bv => wireEval cStep2 (.cons bv (.cons (t := kemInT) x .nil)))) P nQ
  rw [simulateQ_bind]
  refine (isQueryBoundP_bind (n := 0) (m := nQ) (isQueryBoundP_simulateQ_wireIso_sample hw0 hCoin _) fun bv _ => ?_).mono (by omega)
  change IsQueryBoundP (simulateQ ws.wireIso.impl
    (wireEval (reSampC f (.query (I := pqKemCcaIface) (Sum.inl (Sum.inl PTag.kemEncaps))
        (show Expr pqAtomicOps [_root_.ReductionDsl.BV256, kemInT] (.prod (PB 1568) (PB 32)) from
          .pair (.fst (.var (.succ .zero)))
            (.op (O := pqAtomicOps) AtomicPureOp.bv256ToPbytes32 (.var .zero)))))
        (.cons bv (.cons x .nil)) >>=
      fun o => wireEval cStep3 (.cons o (.cons bv (.cons x .nil))))) P nQ
  rw [simulateQ_bind]
  refine (isQueryBoundP_bind (n := nQ) (m := 0) ?_ fun o _ => ?_).mono (by omega)
  · change IsQueryBoundP (simulateQ ws.wireIso.impl
      (liftM (OracleSpec.query (spec := unifSpec + wireSpec (reSampI pqKemCcaIface f))
        (.inr ⟨Sum.inl (Sum.inl PTag.kemEncaps), (x.1, word256ToBytes bv)⟩)))) P nQ
    rw [simulateQ_query]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, WireIso.impl_inr,
      isQueryBoundP_map_iff]
    change IsQueryBoundP (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec))
      (.inr (.inl (.kemEncaps x.1 (word256ToBytes bv)))))) P nQ
    rw [isQueryBoundP_query_iff]
    exact hQ x.1 (word256ToBytes bv)
  · cases o with
    | none =>
        change IsQueryBoundP (simulateQ ws.wireIso.impl
          (wireEval (reSampC f (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit))
              (.cons (t := .opt (.prod (PB 32) (PB 1568))) (none : Option (Bytes × Bytes))
                (.cons (t := _root_.ReductionDsl.BV256) bv (.cons (t := kemInT) x .nil))) >>=
            fun b => pure (b, ()))) P 0
        rw [simulateQ_bind]
        refine (isQueryBoundP_bind (n := 0) (m := 0)
          (isQueryBoundP_simulateQ_wireIso_sample hw0 hCoin _) fun _ _ => by
            rw [simulateQ_pure]; exact isQueryBoundP_pure _ _ _).mono (by omega)
    | some p =>
        change IsQueryBoundP (simulateQ ws.wireIso.impl
          (if (p.2 == x.2.1) = true then pure (p.1 == x.2.2, ())
           else wireEval (reSampC f (.sample (I := pqKemCcaIface) UniformSamplerTag.bool .unit))
               (.cons (t := .prod (PB 32) (PB 1568)) p
                 (.cons (t := .opt (.prod (PB 32) (PB 1568))) (some p : Option (Bytes × Bytes))
                   (.cons (t := _root_.ReductionDsl.BV256) bv (.cons (t := kemInT) x .nil)))) >>=
             fun b => pure (b, ()))) P 0
        split_ifs
        · rw [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
        · rw [simulateQ_bind]
          refine (isQueryBoundP_bind (n := 0) (m := 0)
            (isQueryBoundP_simulateQ_wireIso_sample hw0 hCoin _) fun _ _ => by
              rw [simulateQ_pure]; exact isQueryBoundP_pure _ _ _).mono (by omega)

theorem ctCollNat_bounded (w : ℕ) (hw : RAMWordWindow w) :
    (ctCollNat w hw).Bounded := by
  constructor
  · intro pk ct ss
    dsimp only [ctCollNat]
    rw [isQueryBoundP_routeUnifAssoc]
    exact isQueryBoundP_ctCollNatG hw
      (fun u => by simp [Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.assocDom])
      (fun _ _ h => by simp [Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.assocDom] at h)
      (pk, ct, ss)
  · intro pk ct ss
    dsimp only [ctCollNat]
    rw [isQueryBoundP_routeUnifAssoc]
    exact isQueryBoundP_ctCollNatG hw
      (fun u => by simp [Computational.Proofs.WordRAM.Link.PqxdhLink1Witness.assocDom, isPrimQuery])
      (fun _ _ _ => Nat.one_pos) (pk, ct, ss)

private theorem simulateQ_wireIso_reSamp_eq_eval {w : ℕ} (hw : 0 < w)
    (P : Primitives) (decImpl : QueryImpl kemCcaSpec ProbComp)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI pqKemCcaIface (pqBaseSampFn w hw)) Γ t) (ρ : Env Γ) :
    let ws := (pqKemCcaWireSecW tightWidths).reSamp (pqBaseSampFn w hw)
    letI := ws.domCodec
    letI := ws.pairCodec
    simulateQ (primBaseImpl P + decImpl)
      (simulateQ (routeUnifAssoc primSpec kemCcaSpec)
        (simulateQ ws.wireIso.impl (wireEval cm ρ))) =
    simulateQ (primBaseImpl P + decImpl) (cm.eval ρ) := by
  intro ws
  let _ := ws.domCodec
  let _ := ws.pairCodec
  rw [simulateQ_comp_eq, simulateQ_comp_eq]
  have hImpl :
      ((primBaseImpl P + decImpl) ∘ₛ routeUnifAssoc primSpec kemCcaSpec) ∘ₛ
        ws.wireIso.impl =
      (primBaseImpl P + decImpl) ∘ₛ
        Computational.Proofs.WordRAM.Compile.Interface.wireBridge
          (reSampI pqKemCcaIface (pqBaseSampFn w hw)) := by
    funext q
    cases q with
    | inl u =>
        change simulateQ ((primBaseImpl P + decImpl) ∘ₛ routeUnifAssoc primSpec kemCcaSpec)
          (ws.wireIso.impl (.inl u)) = _
        rw [WireIso.impl_inl]
        rfl
    | inr gx =>
        rcases gx with ⟨g, x⟩
        cases g with
        | inl t =>
            change simulateQ ((primBaseImpl P + decImpl) ∘ₛ routeUnifAssoc primSpec kemCcaSpec)
              (ws.wireIso.impl (.inr ⟨.inl t, x⟩)) = _
            rw [WireIso.impl_inr, simulateQ_map]
            dsimp only [ws, pqKemCcaWireSecW,
              Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec.reSamp,
              Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec.wireIso]
            change (t.dec x <$> simulateQ ((primBaseImpl P + decImpl) ∘ₛ routeUnifAssoc primSpec kemCcaSpec)
              (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec))
                (Sum.inr (Sum.inl (t.enc x)))))) =
              simulateQ (primBaseImpl P + decImpl)
                (t.dec x <$> liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec)
                  (Sum.inl (Sum.inr (t.enc x)))))
            rw [simulateQ_map, simulateQ_query, simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
            change (t.dec x <$> simulateQ (primBaseImpl P + decImpl)
              (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (Sum.inl (Sum.inr (t.enc x)))))) = _
            rw [simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
        | inr u =>
            cases u
            change simulateQ ((primBaseImpl P + decImpl) ∘ₛ routeUnifAssoc primSpec kemCcaSpec)
              (ws.wireIso.impl (.inr ⟨.inr (), x⟩)) = _
            rw [WireIso.impl_inr, simulateQ_map]
            dsimp only [ws, pqKemCcaWireSecW,
              Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec.reSamp,
              Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec.wireIso]
            change (id <$> simulateQ ((primBaseImpl P + decImpl) ∘ₛ routeUnifAssoc primSpec kemCcaSpec)
              (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec))
                (Sum.inr (Sum.inr (.decaps x)))))) =
              simulateQ (primBaseImpl P + decImpl)
                (id <$> liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec)
                  (Sum.inr (.decaps x))))
            rw [simulateQ_map, simulateQ_query, simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
            change simulateQ (primBaseImpl P + decImpl)
              (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (Sum.inr (.decaps x)))) = _
            rw [simulateQ_query]
            simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rw [hImpl, ← simulateQ_comp_eq,
    Computational.Proofs.WordRAM.Compile.WireBridge.wireBridge_sound]

private theorem ctCollC_eval_eq (P : Primitives) (decImpl : QueryImpl kemCcaSpec ProbComp)
    (pk ctStar ssStar : Bytes) :
    simulateQ (primBaseImpl P + decImpl) (Prod.fst <$> ctCollC.eval (.cons (pk, ctStar, ssStar) .nil)) =
    simulateQ (primBaseImpl P + decImpl) (hndlCtCollSpecAdv.run pk ctStar ssStar) := by
  have hEmbed : ∀ {α : Type} (mx : ProbComp α),
      simulateQ (primBaseImpl P + decImpl)
        (simulateQ (fun u => (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))) :
          OracleComp (PrimBaseSpec + kemCcaSpec) _)) mx) = mx := by
    intro α mx
    induction mx using OracleComp.inductionOn with
    | pure a => simp
    | query_bind u k ih =>
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        change (primBaseImpl P (.inl u) >>= fun v => _) = _
        rw [primBaseImpl_inl]
        exact bind_congr fun v => ih v
  have hEmbed2 : ∀ {α : Type} (mx : ProbComp α),
      simulateQ (primBaseImpl P + decImpl) (embedUnifTo (C := kemCcaSpec) mx) = mx := by
    intro α mx
    induction mx using OracleComp.inductionOn with
    | pure a => simp [embedUnifTo]
    | query_bind u k ih =>
        change simulateQ (primBaseImpl P + decImpl)
          (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))) >>= fun v =>
            embedUnifTo (C := kemCcaSpec) (k v)) = _
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map]
        change (primBaseImpl P (.inl u) >>= fun v => _) = _
        rw [primBaseImpl_inl]
        exact bind_congr fun v => ih v
  have hSpec : hndlCtCollSpecAdv.run pk ctStar ssStar =
      (do
        let coins₂ ← embedUnifTo (C := kemCcaSpec) sampleCoins32
        match ← primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂) with
        | none => embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)
        | some (ss₂, ct₂) =>
            if ct₂ == ctStar then pure (ss₂ == ssStar)
            else embedUnifTo (C := kemCcaSpec) ($ᵗ Bool)) := by
    have hE : ∀ {α : Type} (mx : ProbComp α),
        Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec
          (embedUnifTo (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) mx) =
        embedUnifTo (C := kemCcaSpec) mx := by
      intro α mx
      induction mx using OracleComp.inductionOn with
      | pure a => simp [Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec, embedUnifTo]
      | query_bind u k ih =>
          change Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec
            (liftM (OracleSpec.query
              (spec := PrimBaseSpec + Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec)
              (Sum.inl (Sum.inl u))) >>= fun v => embedUnifTo (k v)) = _
          unfold Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map]
          exact bind_congr fun v => ih v
    have hQ : ∀ (coins₂ : Bytes),
        Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec
          (primChalQ (C := Computational.Proofs.Hndl.Pqxdh.Defs.kemCcaSpec) (.kemEncaps pk coins₂)) =
        primChalQ (C := kemCcaSpec) (.kemEncaps pk coins₂) := by
      intro coins₂
      unfold Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec primChalQ
      simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    unfold hndlCtCollSpecAdv kemCcaAdvPqxdhToSpec ctCollAdv
    dsimp only
    rw [Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec, simulateQ_bind]
    change (Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec
      (embedUnifTo sampleCoins32) >>= fun coins₂ =>
      Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec _) = _
    rw [hE]
    refine bind_congr fun coins₂ => ?_
    unfold Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec
    rw [simulateQ_bind]
    change (Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec
      (primChalQ (.kemEncaps pk coins₂)) >>= fun res =>
      Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec _) = _
    rw [hQ]
    refine bind_congr fun res => ?_
    cases res with
    | none => exact hE ($ᵗ Bool)
    | some p =>
        dsimp only
        split_ifs
        · simp [Computational.Proofs.Hndl.Glue.GameEquivBase.kemCcaCompPqxdhToSpec]
        · exact hE ($ᵗ Bool)
  rw [hSpec]
  dsimp only [ctCollC, Comp.eval, Expr.eval, Env.get, Iface.liftP]
  rw [simulateQ_map, map_eq_bind_pure_comp, simulateQ_bind, bind_assoc, simulateQ_bind, hEmbed2]
  have hSampBv :
      simulateQ (primBaseImpl P + decImpl)
        (simulateQ (fun u => (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))) :
          OracleComp (PrimBaseSpec + kemCcaSpec) _)) ($ᵗ BitVec 256)) = ($ᵗ BitVec 256) :=
    hEmbed ($ᵗ BitVec 256)
  change (simulateQ (primBaseImpl P + decImpl)
      (simulateQ (fun u => (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))) :
        OracleComp (PrimBaseSpec + kemCcaSpec) _)) ($ᵗ BitVec 256)) >>= _) = _
  rw [hSampBv]
  unfold sampleCoins32 sampleBytes32
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun bv => ?_
  dsimp only [Function.comp]
  rw [pure_bind, simulateQ_bind, bind_assoc, simulateQ_bind]
  have hQ1 :
      simulateQ (primBaseImpl P + decImpl)
        (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec)
          (.inl (.inr (.kemEncaps pk (word256ToBytes bv))))) :
          OracleComp (PrimBaseSpec + kemCcaSpec) _) =
      pure (P.kemEncaps pk (word256ToBytes bv)) := by
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rfl
  have hQ2 :
      simulateQ (primBaseImpl P + decImpl)
        (primChalQ (C := kemCcaSpec) (.kemEncaps pk (word256ToBytes bv))) =
      pure (P.kemEncaps pk (word256ToBytes bv)) := by
    unfold primChalQ
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rfl
  change ((simulateQ (primBaseImpl P + decImpl)
      (id <$> (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec)
        (.inl (.inr (.kemEncaps pk (word256ToBytes bv))))) :
        OracleComp (PrimBaseSpec + kemCcaSpec) _))) >>= _) = _
  rw [simulateQ_map, id_map, hQ1, hQ2, pure_bind, pure_bind]
  cases P.kemEncaps pk (word256ToBytes bv) with
  | none =>
      change (simulateQ (primBaseImpl P + decImpl)
        ((simulateQ (fun u => (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))) :
          OracleComp (PrimBaseSpec + kemCcaSpec) _)) ($ᵗ Bool)) >>= fun b => pure (b, ())) >>=
        pure ∘ Prod.fst) = simulateQ (primBaseImpl P + decImpl) (embedUnifTo ($ᵗ Bool))
      rw [simulateQ_bind, bind_assoc, hEmbed, hEmbed2]
      refine bind_congr fun b => ?_
      simp
  | some p =>
      rcases p with ⟨ss₂, ct₂⟩
      dsimp only
      change (simulateQ (primBaseImpl P + decImpl)
        (if (ct₂ == ctStar) then pure (ss₂ == ssStar, ()) else
          (simulateQ (fun u => (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (.inl (.inl u))) :
            OracleComp (PrimBaseSpec + kemCcaSpec) _)) ($ᵗ Bool)) >>= fun b => pure (b, ())) >>=
        pure ∘ Prod.fst) = _
      by_cases hCt : (ct₂ == ctStar) = true
      · simp [hCt]
      · simp only [Bool.eq_false_iff.mpr hCt, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_bind, bind_assoc, hEmbed, hEmbed2]
        refine bind_congr fun b => ?_
        simp

/-- Exact `KemIndCca` advantage equality between `ctCollNat w hw` and `hndlCtCollSpecAdv`. -/
theorem kemIndCca_ctCollNat_eq (P : Primitives) (w : ℕ) (hw : RAMWordWindow w) :
    KemIndCca P (ctCollNat w hw) = KemIndCca P hndlCtCollSpecAdv := by
  have hw0 : 0 < w := by have := hw.1; omega
  suffices hDist : 𝒟[kemIndCcaExp P (ctCollNat w hw)] = 𝒟[kemIndCcaExp P hndlCtCollSpecAdv] by
    unfold KemIndCca; rw [hDist]
  unfold kemIndCcaExp
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b =>
    evalDist_bind_congr (sampleKemKeyGen P) _ _ fun kp =>
    evalDist_bind_congr sampleCoins32 _ _ fun r => ?_
  cases hEnc : P.kemEncaps kp.1 r with
  | none => rfl
  | some p =>
      rcases p with ⟨ss0, ctStar⟩
      dsimp only
      refine evalDist_bind_congr sampleBytes32 _ _ fun ss1 => ?_
      set ssStar := if b then ss0 else ss1
      set decImpl : QueryImpl kemCcaSpec ProbComp := fun (.decaps ct) =>
        if ct == ctStar || ct.length != SignalPqxdh.kyberCtLen then pure none else pure (P.kemDecaps kp.2 ct)
      have hRunEq :
          simulateQ (primBaseImpl P + decImpl) ((ctCollNat w hw).run kp.1 ctStar ssStar) =ᵈ
          simulateQ (primBaseImpl P + decImpl) (hndlCtCollSpecAdv.run kp.1 ctStar ssStar) := by
        dsimp only [ctCollNat, ctCollNatG]
        rw [simulateQ_map, simulateQ_map, simulateQ_wireIso_reSamp_eq_eval hw0 P decImpl,
          ← simulateQ_map]
        have hDeq : DEqS (fun n => pqKemCcaIface.fwdU n)
            ((reSampC (pqBaseSampFn w hw0) ctCollC).eval (.cons (kp.1, ctStar, ssStar) .nil))
            (ctCollC.eval (.cons (kp.1, ctStar, ssStar) .nil)) :=
          eval_reSampC (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0) ctCollC
            (.cons (kp.1, ctStar, ssStar) .nil)
        have hLiftState : ∀ {α : Type} (oa : OracleComp (PrimBaseSpec + kemCcaSpec) α),
            Prod.fst <$> (simulateQ (fun q => StateT.lift (σ := PUnit) ((primBaseImpl P + decImpl) q)) oa).run () =
            simulateQ (primBaseImpl P + decImpl) oa := by
          intro α oa
          induction oa using OracleComp.inductionOn with
          | pure a => simp
          | query_bind q k ih =>
              simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
                OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_lift, map_bind]
              rw [bind_assoc]
              refine bind_congr fun v => ?_
              rw [pure_bind]
              exact ih v
        have hStEq := hDeq PUnit (fun q => StateT.lift ((primBaseImpl P + decImpl) q)) (fun n s => by
          dsimp only [pqKemCcaIface, SignalPqxdh.Costed.pqAuthChalIface]
          change (simulateQ (fun q => StateT.lift ((primBaseImpl P + decImpl) q))
            (liftM (OracleSpec.query (spec := PrimBaseSpec + kemCcaSpec) (Sum.inl (Sum.inl n))))).run s =ᵈ _
          rw [simulateQ_query]
          change (StateT.lift (primBaseImpl P (.inl n))).run s =ᵈ _
          rw [StateT.run_lift, primBaseImpl_inl P n]
          exact EvalDistEq.refl _) ()
        have hSimDeq :
            simulateQ (primBaseImpl P + decImpl)
              ((ctCollCR w hw).eval (.cons (kp.1, ctStar, ssStar) .nil)) =ᵈ
            simulateQ (primBaseImpl P + decImpl)
              (ctCollC.eval (.cons (kp.1, ctStar, ssStar) .nil)) := by
          have hMap := EvalDistEq.map_congr Prod.fst hStEq
          rw [hLiftState, hLiftState] at hMap
          exact hMap
        have hFst := EvalDistEq.map_congr Prod.fst hSimDeq
        rw [← simulateQ_map, ← simulateQ_map, ctCollC_eval_eq P decImpl kp.1 ctStar ssStar] at hFst
        exact hFst
      exact evalDistEq_iff_evalDist_eq.mp
        (EvalDistEq.bind_congr hRunEq fun _ => EvalDistEq.refl _)

/-! ## §2. Single-Phase Native Word-RAM Compilation & `KemIndCcaNativeRAMWithin` -/

private theorem ramStep_touched_card_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (p : RAMProgram r) (c : RAMCfg r)
    {st : MainSecurity.RAMStep r} (hst : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    match st with
    | .next c' => c'.touched.card ≤ c.touched.card + (c'.time - c.time) ∧ c.time ≤ c'.time
    | .halt _ c' => c'.touched.card ≤ c.touched.card + (c'.time - c.time) ∧ c.time ≤ c'.time
    | .fault => True := by
  unfold ramStep at hst
  cases hpc : p[c.pc]? with
  | none => simp [hpc] at hst; subst hst; trivial
  | some instr =>
      simp only [hpc] at hst
      cases instr with
      | const d v =>
          dsimp only at hst
          by_cases hF : Fits w v
          · simp only [hF, ↓reduceIte, mem_support_pure_iff] at hst; subst hst
            exact ⟨by simp, by dsimp only; omega⟩
          · simp only [hF, ↓reduceIte, mem_support_pure_iff] at hst; subst hst; trivial
      | copy d s =>
          dsimp only at hst; simp only [mem_support_pure_iff] at hst; subst hst
          exact ⟨by simp, by dsimp only; omega⟩
      | bin f d i j =>
          dsimp only at hst
          by_cases hF : Fits w (f.eval (c.data.regs i) (c.data.regs j))
          · simp only [hF, ↓reduceIte, mem_support_pure_iff] at hst; subst hst
            exact ⟨by simp, by dsimp only; omega⟩
          · simp only [hF, ↓reduceIte, mem_support_pure_iff] at hst; subst hst; trivial
      | load d a =>
          dsimp only at hst; simp only [mem_support_pure_iff] at hst; subst hst
          have hIns := Finset.card_insert_le (c.data.regs a) c.touched
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      | store a s =>
          dsimp only at hst; simp only [mem_support_pure_iff] at hst; subst hst
          have hIns := Finset.card_insert_le (c.data.regs a) c.touched
          exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      | jump t =>
          dsimp only at hst; simp only [mem_support_pure_iff] at hst; subst hst
          exact ⟨by simp, by dsimp only; omega⟩
      | branch cnd t =>
          dsimp only at hst; simp only [mem_support_pure_iff] at hst; subst hst
          exact ⟨by simp, by dsimp only; omega⟩
      | rand d s =>
          dsimp only at hst; simp only [mem_support_bind_iff] at hst
          obtain ⟨v, -, hst⟩ := hst
          by_cases hF : Fits w v.val
          · simp only [hF, ↓reduceIte, mem_support_pure_iff] at hst; subst hst
            exact ⟨by simp, by dsimp only; omega⟩
          · simp only [hF, ↓reduceIte, mem_support_pure_iff] at hst; subst hst; trivial
      | query ptr len out outLen =>
          dsimp only at hst
          split_ifs at hst with hF
          · cases hDec : BitCodec.decode (α := spec.Domain)
                (MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => simp [hDec] at hst; subst hst; trivial
            | some qr =>
                simp only [hDec, mem_support_bind_iff] at hst
                obtain ⟨ans, -, hst⟩ := hst
                split_ifs at hst with hOk
                · simp only [mem_support_pure_iff] at hst; subst hst
                  dsimp only
                  have hU1 := Finset.card_union_le
                    (c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
                    (Finset.Ico (c.data.regs out) (c.data.regs out + (packBits w (BitCodec.encode (⟨qr.1, ans⟩ : Σ q, spec.Range q))).length))
                  have hU2 := Finset.card_union_le c.touched
                    (Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
                  rw [Nat.card_Ico] at hU1 hU2
                  omega
                · simp only [mem_support_pure_iff] at hst; subst hst; trivial
          · simp only [mem_support_pure_iff] at hst; subst hst; trivial
      | «macro» id ptr len out outLen =>
          dsimp only at hst
          split_ifs at hst
          · simp [RAMMacros.none] at hst; subst hst; trivial
          · simp at hst; subst hst; trivial
      | halt ptr len =>
          dsimp only at hst
          split_ifs at hst
          · simp only [mem_support_pure_iff] at hst; subst hst
            dsimp only
            have hU := Finset.card_union_le c.touched
              (Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)))
            rw [Nat.card_Ico] at hU
            omega
          · simp only [mem_support_pure_iff] at hst; subst hst; trivial

private theorem ramRunWithin_touched_card_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c : RAMCfg r) {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      c_end.touched.card ≤ c.touched.card + (c_end.time - c.time) ∧ c.time ≤ c_end.time
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_end, h => by
      simp only [ramRunWithin, mem_support_bind_iff] at h
      obtain ⟨st, hst, hRest⟩ := h
      unfold ramStepWithin at hst
      cases hpc : p[c.pc]? with
      | none => simp [hpc] at hst; subst hst; simp at hRest
      | some instr =>
          simp only [hpc] at hst
          split_ifs at hst with hPre
          · simp only [mem_support_bind_iff] at hst
            obtain ⟨st₀, hst₀, hst⟩ := hst
            have hCard₀ := ramStep_touched_card_le p c hst₀
            cases st₀ with
            | fault =>
                dsimp only at hst; simp only [mem_support_pure_iff] at hst; subst hst; simp at hRest
            | halt o₁ c₁ =>
                dsimp only at hst hCard₀
                split_ifs at hst
                · simp only [mem_support_pure_iff] at hst; subst hst
                  simp only [mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hRest
                  obtain ⟨-, rfl⟩ := hRest
                  exact hCard₀
                · simp only [mem_support_pure_iff] at hst; subst hst; simp at hRest
            | next c₁ =>
                dsimp only at hst hCard₀
                split_ifs at hst
                · simp only [mem_support_pure_iff] at hst; subst hst
                  have hIH := ramRunWithin_touched_card_le p fuel c₁ hRest
                  omega
                · simp only [mem_support_pure_iff] at hst; subst hst; simp at hRest
          · simp only [mem_support_pure_iff] at hst; subst hst; simp at hRest

/-- Native phase code parameters for `ctCollProg w hw` (fits well inside `2 ^ 26` time and
`2 ^ 24` description bits for all `64 ≤ w ≤ 192`). -/
@[expose] def ctCollFB : ℕ := 2 ^ 16 + 8
@[expose] def ctCollHB : ℕ := 2 ^ 16 + 2048
@[expose] def ctCollRoom : ℕ := 2000
@[expose] def ctCollTD : ℕ := 2 ^ 23
@[expose] def ctCollTS : ℕ := 16384
@[expose] def ctCollXMax : ℕ := 2 ^ 25

@[expose] def ctCollPC (w : ℕ) (hw : RAMWordWindow w) : PhaseCode :=
  natInitPC (w := w) (enc := sEnc (S := pqAtomicSig)) (by have := hw.1; omega)
    ctCollFB ctCollHB ctCollRoom ctCollXMax
    (compLen (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w
        (by have := hw.1; omega) (pqBaseSampFn w (by have := hw.1; omega)) rfl
        (pqKemCcaQuerySer (by have := hw.1; omega)) (2 ^ 17))
      (ctCollCR w hw))
    ctCollTD ctCollTS kemInLay (layW_kemIn (by have := hw.1; omega)) (boolSer w)

@[expose] def ctCollProg (w : ℕ) (hw : RAMWordWindow w) : RAMProgram numRegs :=
  compilePhase w (pqEMF w)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w
      (by have := hw.1; omega) (pqBaseSampFn w (by have := hw.1; omega)) rfl
      (pqKemCcaQuerySer (by have := hw.1; omega)) (2 ^ 17))
    (ctCollPC w hw) (ctCollCR w hw)

@[expose] def ctCollFuel (w : ℕ) (hw : RAMWordWindow w) : ℕ :=
  phaseFuel 35 (ctCollPC w hw) (ctCollCR w hw)

private theorem ctCollC_opsB : compOpsB pqMFOpB ctCollC = true := by decide

private theorem ctCollCR_opsB (w : ℕ) (hw : RAMWordWindow w) :
    compOpsB pqMFOpB (ctCollCR w hw) = true := by
  rw [ctCollCR, Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.compOpsB_reSampC]
  exact ctCollC_opsB

private theorem ctCollCR_queriesIn (w : ℕ) (hw : RAMWordWindow w) :
    QueriesIn (I := reSampI pqKemCcaIface (pqBaseSampFn w (by have := hw.1; omega)))
      (CanonKemCcaTag tightWidths) (ctCollCR w hw) := by
  simp [ctCollCR, ctCollC, reSampC, QueriesIn, CanonKemCcaTag,
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.CanonAuthPTag]

private theorem ctCollCR_queries_le (w : ℕ) (hw : RAMWordWindow w) :
    (ctCollCR w hw).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  simp [ctCollCR, ctCollC, reSampC, _root_.ReductionDsl.Comp.queries]

private theorem compSize_reSampC {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), (reSampC f c).size = c.size
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f c, compSize_reSampC f k]
  | _, _, .ite _ c d => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f c, compSize_reSampC f d]
  | _, _, .caseOpt _ n s => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f n, compSize_reSampC f s]
  | _, _, .caseSum _ l r => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f l, compSize_reSampC f r]
  | _, _, .sample _ _ => rfl
  | _, _, .query _ _ => rfl
  | _, _, .iter _ _ body => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f body]
  | _, _, .findM _ _ p => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f p]
  | _, _, .anyM _ _ p => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f p]
  | _, _, .mapM _ _ g => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f g]
  | _, _, .consumeFirstM _ _ p _ => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f p]
  | _, _, .foldM _ _ _ g => by simp only [reSampC, _root_.ReductionDsl.Comp.size, compSize_reSampC f g]

private theorem compNodes_reSampC {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (reSampC f c) =
        Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f c, compNodes_reSampC f k]
  | _, _, .ite _ c d => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f c, compNodes_reSampC f d]
  | _, _, .caseOpt _ n s => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f n, compNodes_reSampC f s]
  | _, _, .caseSum _ l r => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f l, compNodes_reSampC f r]
  | _, _, .sample _ _ => rfl
  | _, _, .query _ _ => rfl
  | _, _, .iter _ _ body => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f body]
  | _, _, .findM _ _ p => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f p]
  | _, _, .anyM _ _ p => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f p]
  | _, _, .mapM _ _ g => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f g]
  | _, _, .consumeFirstM _ _ p _ => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f p]
  | _, _, .foldM _ _ _ g => by simp only [reSampC, Computational.Proofs.WordRAM.Compile.CodeSize.compNodes, compNodes_reSampC f g]

private theorem compOpW_reSampC {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (wO : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compOpW wO (reSampC f c) = compOpW wO c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by simp only [reSampC, compOpW, compOpW_reSampC f wO c, compOpW_reSampC f wO k]
  | _, _, .ite _ c d => by simp only [reSampC, compOpW, compOpW_reSampC f wO c, compOpW_reSampC f wO d]
  | _, _, .caseOpt _ n s => by simp only [reSampC, compOpW, compOpW_reSampC f wO n, compOpW_reSampC f wO s]
  | _, _, .caseSum _ l r => by simp only [reSampC, compOpW, compOpW_reSampC f wO l, compOpW_reSampC f wO r]
  | _, _, .sample _ _ => rfl
  | _, _, .query _ _ => rfl
  | _, _, .iter _ _ body => by simp only [reSampC, compOpW, compOpW_reSampC f wO body]
  | _, _, .findM _ _ p => by simp only [reSampC, compOpW, compOpW_reSampC f wO p]
  | _, _, .anyM _ _ p => by simp only [reSampC, compOpW, compOpW_reSampC f wO p]
  | _, _, .mapM _ _ g => by simp only [reSampC, compOpW, compOpW_reSampC f wO g]
  | _, _, .consumeFirstM _ _ p _ => by simp only [reSampC, compOpW, compOpW_reSampC f wO p]
  | _, _, .foldM _ _ _ g => by simp only [reSampC, compOpW, compOpW_reSampC f wO g]

private theorem compSamps_reSampC {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps (reSampC f c) =
        Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f c, compSamps_reSampC f k]
  | _, _, .ite _ c d => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f c, compSamps_reSampC f d]
  | _, _, .caseOpt _ n s => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f n, compSamps_reSampC f s]
  | _, _, .caseSum _ l r => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f l, compSamps_reSampC f r]
  | _, _, .sample _ _ => rfl
  | _, _, .query _ _ => rfl
  | _, _, .iter _ _ body => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f body]
  | _, _, .findM _ _ p => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f p]
  | _, _, .anyM _ _ p => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f p]
  | _, _, .mapM _ _ g => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f g]
  | _, _, .consumeFirstM _ _ p _ => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f p]
  | _, _, .foldM _ _ _ g => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps, compSamps_reSampC f g]

private theorem compQueries_reSampC {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries (reSampC f c) =
        Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f c, compQueries_reSampC f k]
  | _, _, .ite _ c d => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f c, compQueries_reSampC f d]
  | _, _, .caseOpt _ n s => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f n, compQueries_reSampC f s]
  | _, _, .caseSum _ l r => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f l, compQueries_reSampC f r]
  | _, _, .sample _ _ => rfl
  | _, _, .query _ _ => rfl
  | _, _, .iter _ _ body => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f body]
  | _, _, .findM _ _ p => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f p]
  | _, _, .anyM _ _ p => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f p]
  | _, _, .mapM _ _ g => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f g]
  | _, _, .consumeFirstM _ _ p _ => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f p]
  | _, _, .foldM _ _ _ g => by simp only [reSampC, Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries, compQueries_reSampC f g]

private theorem ctCollCR_cost_le (w : ℕ) (hw : RAMWordWindow w) :
    (ctCollCR w hw).cost ≤ 10000 := by
  have hCost : (ctCollCR w hw).cost = ctCollC.cost := by
    simp [ctCollCR, ctCollC, reSampC, _root_.ReductionDsl.Comp.cost, pqKemCcaIface,
      SignalPqxdh.Costed.pqAuthChalIface, reSampI]
  rw [hCost]
  decide

private theorem ctCollFuel_le (w : ℕ) (hw : RAMWordWindow w) :
    ctCollFuel w hw ≤ 2 ^ 26 := by
  have hCost := ctCollCR_cost_le w hw
  unfold ctCollFuel phaseFuel ctCollPC natInitPC ctCollTD ctCollTS ctCollXMax
  dsimp only
  omega

private theorem ctCollCR_size_le (w : ℕ) (hw : RAMWordWindow w) :
    (ctCollCR w hw).size ≤ 45 := by
  rw [ctCollCR, compSize_reSampC]
  decide

private theorem ctCollCR_compNodes_le (w : ℕ) (hw : RAMWordWindow w) :
    Computational.Proofs.WordRAM.Compile.CodeSize.compNodes (ctCollCR w hw) ≤ 60 := by
  rw [ctCollCR, compNodes_reSampC]
  decide

private theorem ctCollCR_compLen_le (w : ℕ) (hw : RAMWordWindow w) :
    compLen (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w
        (by have := hw.1; omega) (pqBaseSampFn w (by have := hw.1; omega)) rfl
        (pqKemCcaQuerySer (by have := hw.1; omega)) (2 ^ 17))
      (ctCollCR w hw) ≤ 69000 := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hw64 : 64 ≤ w := hw.1
  have hEL := pqEMF_extL w hw64 (C := 1145) (by omega)
  have hECL := pqECNatReSamp_extLC (C := 1145) (w := w) (cap := 2 ^ 17) hw64 le_rfl
    (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0)
  have hLe := Computational.Proofs.WordRAM.Compile.CodeSizeComp.compLen_le_nodes
    (pqEMF w)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
      (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17))
    (by omega) hEL hECL (ctCollCR w hw)
  have hN := ctCollCR_compNodes_le w hw
  omega

private theorem ctCollCR_opW_le (w : ℕ) (hw : RAMWordWindow w) :
    compOpW Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.pqOpW1954 (ctCollCR w hw) ≤
      10000 := by
  rw [ctCollCR, compOpW_reSampC]
  decide

private theorem ctCollCR_samps_le (w : ℕ) (hw : RAMWordWindow w) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps (ctCollCR w hw) ≤ 3 := by
  rw [ctCollCR, compSamps_reSampC]
  decide

private theorem ctCollCR_qrys_le (w : ℕ) (hw : RAMWordWindow w) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries (ctCollCR w hw) ≤ 1 := by
  rw [ctCollCR, compQueries_reSampC]
  decide

private theorem ctCollPC_phaseOK (w : ℕ) (hw : RAMWordWindow w) :
    Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 500 0 3
      (ctCollPC w hw) := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hw64 : 64 ≤ w := hw.1
  have hw192 : w ≤ 192 := hw.2
  have hLenLe := ctCollCR_compLen_le w hw
  have hBoolLen : (boolSer w).len ≤ 80 := by
    unfold boolSer
    have h := flatSer_len_le (S := pqAtomicSig) (w := w)
      Computational.Proofs.WordRAM.Native.PqPhaseLaySer.regLen_ge13 .bool trivial []
    exact h.trans (by decide)
  have hBoolSp : ∀ o, o + (boolSer w).len ≤ 2 ^ 20 →
      Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallP (2 ^ 20) ((boolSer w).code o) :=
    fun o ho => sp_flatSer _ .bool trivial [] o ho
  have hEnd : 1 + 262 + 5 +
      compLen (pqEMF w)
        (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
          (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17))
        (ctCollCR w hw) + 7 +
      (12 + (boolSer w).len) ≤ 2 ^ 20 := by
    omega
  have hPC := natInitPC_size_wide (S := pqAtomicSig) (w := w) (N₀ := 2 ^ 20)
    (enc := sEnc (S := pqAtomicSig)) hw0 (by decide) (by omega) ctCollFB ctCollHB ctCollRoom
    ctCollXMax
    (compLen (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
        (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17))
      (ctCollCR w hw))
    ctCollTD ctCollTS kemInLay (layW_kemIn (by omega)) kemInLay_noList
    (by rw [kemInLay_layMaxK]; decide) (boolSer w) (dst := 3) (by decide)
    hBoolSp (by rw [kemInLay_phaseDesLen]; exact hEnd)
  have hWideZero : wideSum (2 ^ 20) (ctCollPC w hw).pre + wideSum (2 ^ 20) (ctCollPC w hw).suf = 0 := by
    unfold ctCollPC
    rw [hPC.2.1]
    have h1 : Computational.Proofs.WordRAM.Compile.CodeSize.wideBits (2 ^ 20)
        (RAMInstr.const Computational.Proofs.WordRAM.Compile.Interface.regHp ctCollHB) = 0 := by
      unfold Computational.Proofs.WordRAM.Compile.CodeSize.wideBits
      exact ite_eq_left (by unfold Computational.Proofs.WordRAM.Compile.CodeSize.fmax ctCollHB; decide)
    have h2 : Computational.Proofs.WordRAM.Compile.CodeSize.wideBits (2 ^ 20)
        (RAMInstr.const Computational.Proofs.WordRAM.Compile.Interface.regFp ctCollFB) = 0 := by
      unfold Computational.Proofs.WordRAM.Compile.CodeSize.wideBits
      exact ite_eq_left (by unfold Computational.Proofs.WordRAM.Compile.CodeSize.fmax ctCollFB; decide)
    omega
  refine ⟨?_, by omega, fun k hk => le_trans (hPC.2.2 k hk) (by omega), le_rfl⟩
  unfold ctCollPC
  have := hPC.1; rw [kemInLay_phaseDesLen] at this; omega

private theorem phase_bits_le_2_24 {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge I W}
    {w cap : ℕ} (hw : RAMWordWindow w) (hw0 : 0 < w)
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (hI : (reSampI I f).smp = Computational.Proofs.WordRAM.Compile.PqSampR.pqSampR w hw0)
    (Sr : Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer B w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ t) (pc : PhaseCode)
    (hCap : Fits w cap)
    (hPC : Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.NatPhaseOK (2 ^ 20) 500 0 3 pc)
    (hReq : 3 + compReq (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f hI Sr cap) cm ≤ 2 ^ 20)
    (hLen : 500 + compLen (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f hI Sr cap) cm ≤ 2 ^ 20)
    (hLen69 : compLen (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f hI Sr cap) cm ≤ 69000)
    (hLit : Computational.Proofs.WordRAM.Compile.CodeSize.compLitW cm ≤ 2 * 45 + 2 * 60)
    (hOpW : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW
      Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.pqOpW1954 cm ≤ 10000)
    (hSmp : Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compSamps cm ≤ 3)
    (hQry : Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.compQueries cm ≤ 1) :
    ramProgramBits (compilePhase w (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f hI Sr cap) pc cm) + 1 ≤ 2 ^ 24 := by
  have hw64 : 64 ≤ w := hw.1
  have hw192 : w ≤ 192 := hw.2
  obtain ⟨hN0512, hwN0, hNN, hcapN, hnfbN⟩ :=
    Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.wordCap_bounds_of_w64 hw64 hw192 hCap
  have hBits := Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compilePhase_pqECNat_bits_shift
    (N₀ := 2 ^ 20) (N := Computational.Proofs.WordRAM.Compile.UnifSamp.wordCap w)
    (cap := cap) (cP := 500) (Wpc := 0) (dstMax := 3)
    hw64 hw192 hN0512 hwN0 hNN le_rfl hcapN f hI Sr hPC cm hReq hLen
  have hnfb0 : MainSecurity.natFieldBits (2 ^ 20) ≤ 44 :=
    le_trans Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.natFieldBits_two_pow_20_le (by omega)
  have hnfb1 : MainSecurity.natFieldBits (2 ^ 20 + 500 + 1) ≤ 44 :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.Desc.natFieldBits_le_of_lt_two_pow (k := 21) (by omega)
  have hMul1 := Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left hLen69 500) 1)
    (Nat.add_le_add_left hnfb0 44)
  have hMulS := Nat.mul_le_mul hSmp (Nat.mul_le_mul_left 47 hnfbN)
  have hMulQ := Nat.mul_le_mul hQry (Nat.mul_le_mul_left 5 hnfbN)
  omega

private theorem ctCollProg_bits_le (w : ℕ) (hw : RAMWordWindow w) :
    ramProgramBits (ctCollProg w hw) + (BitCodec.encode false).length ≤ 2 ^ 24 := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw.1
  have hCapFit : Fits w (2 ^ 17) := lt_of_lt_of_le (by norm_num) hPow64
  have hSz := ctCollCR_size_le w hw
  have hNodes := ctCollCR_compNodes_le w hw
  have hReqLe :
      compReq (pqEMF w)
        (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
          (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17))
        (ctCollCR w hw) ≤ 7 * 60 :=
    (compReq_pqECNatReSamp_le_nodes (I := pqKemCcaIface) (cap := 2 ^ 17) hw.1
      (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (ctCollCR w hw)).trans
      (Nat.mul_le_mul_left 7 hNodes)
  have hLenLe := ctCollCR_compLen_le w hw
  have hLit' : Computational.Proofs.WordRAM.Compile.CodeSize.compLitW (ctCollCR w hw) ≤ 2 * 45 + 2 * 60 :=
    (Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd.compLitW_le_two_size_nodes
      (ctCollCR w hw)).trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hSz) (Nat.mul_le_mul_left 2 hNodes))
  have hEncF : (BitCodec.encode false).length = 1 := rfl
  unfold ctCollProg
  rw [hEncF]
  exact phase_bits_le_2_24 (I := pqKemCcaIface) (cap := 2 ^ 17) hw hw0 (pqBaseSampFn w hw0) rfl
    (pqKemCcaQuerySer hw0) (ctCollCR w hw) (ctCollPC w hw) hCapFit (ctCollPC_phaseOK w hw)
    ((Nat.add_le_add_left hReqLe 3).trans (by decide))
    ((Nat.add_le_add_left hLenLe 500).trans (by decide))
    hLenLe hLit' (ctCollCR_opW_le w hw) (ctCollCR_samps_le w hw) (ctCollCR_qrys_le w hw)

private theorem mem_gsupp_query {I : Iface pqAtomicSig (PrimBaseSpec + kemCcaSpec)}
    {A : AnsPred I} {g : I.Tag} {Γ : List (Ty pqAtomicSig)}
    {e : Expr pqAtomicOps Γ (I.dom g)} {ρ : Env Γ} {res : (I.cod g).denote}
    (h : res ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp I A
      (wireEval (.query g e) ρ)) : A g (e.eval ρ) res := by
  classical
  change some res ∈ support (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard I A)
    (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩)))).run at h
  rw [simulateQ_query] at h
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
    Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_bind] at h
  have h1 : some res ∈ support (do
      let o ← (OptionT.lift (liftM (OracleSpec.query (spec := unifSpec + wireSpec I)
        (.inr ⟨g, e.eval ρ⟩)) : OracleComp (unifSpec + wireSpec I) (I.cod g).denote)).run
      Option.elimM (pure o) (pure none) fun y =>
        (if A g (e.eval ρ) y then pure y else failure : OptionT _ _).run) := h
  rw [mem_support_bind_iff] at h1
  obtain ⟨o, ho, hy⟩ := h1
  rw [OptionT.run_lift, mem_support_bind_iff] at ho
  obtain ⟨y, -, hy2⟩ := ho
  simp only [mem_support_pure_iff] at hy2
  subst hy2
  change some res ∈ support ((if A g (e.eval ρ) y then pure y else failure : OptionT _ _).run) at hy
  split_ifs at hy with hA
  · simp only [OptionT.run_pure, mem_support_pure_iff, Option.some.injEq] at hy
    subst hy; exact hA
  · simp [OptionT.run_failure] at hy

private def ctCollAns (w : ℕ) (hw0 : 0 < w) :
    AnsPred (reSampI pqKemCcaIface (pqBaseSampFn w hw0))
  | .inl (.inr _), _, _ => True
  | .inl (.inl t), x, y =>
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).nativeAnsA (2 ^ 17) (.inl (.inl t)) x y
  | .inr c, x, y =>
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).nativeAnsA (2 ^ 17) (.inr c) x y

private theorem ctCollCR_compFitsW (w : ℕ) (hw : RAMWordWindow w) (x : Bytes × Bytes × Bytes)
    (hx : (BitCodec.encode x).length ≤ ramWireMin) :
    compFitsW w (sEnc (S := pqAtomicSig))
      (ctCollAns w (by have := hw.1; omega))
      (ctCollCR w hw) (.cons x .nil) := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hw64 : 64 ≤ w := hw.1
  have hw192 : w ≤ 192 := hw.2
  have hPow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hEncX : (BitCodec.encode x).length =
      9 * x.1.length + 1 + (9 * x.2.1.length + 1 + (9 * x.2.2.length + 1)) := by
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len x,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len x.2,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
  have hMin : ramWireMin = 2 ^ 16 := rfl
  have hBvFit : ∀ bv : BitVec 256,
      Fits w (sEnc (S := pqAtomicSig) _root_.ReductionDsl.AtomicSort.bv256 bv).length := fun bv => by
    have hL : (sEnc (S := pqAtomicSig) _root_.ReductionDsl.AtomicSort.bv256 bv).length = 256 :=
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bitvec_len 256 bv
    exact lt_of_lt_of_le (by omega : (sEnc (S := pqAtomicSig) _root_.ReductionDsl.AtomicSort.bv256 bv).length < 2 ^ 64) hPow
  have hW256Fit : ∀ bv : BitVec 256,
      Fits w (sEnc (S := pqAtomicSig) (_root_.ReductionDsl.AtomicSort.pbytes 32)
        (word256ToBytes bv)).length := fun bv => by
    have hW256 : (word256ToBytes bv).length = 32 := by simp [word256ToBytes]
    have hL : (sEnc (S := pqAtomicSig) (_root_.ReductionDsl.AtomicSort.pbytes 32)
        (word256ToBytes bv)).length = 9 * 32 + 1 := by
      change (BitCodec.encode (word256ToBytes bv)).length = 9 * 32 + 1
      rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len, hW256]
    exact lt_of_lt_of_le (by omega : (sEnc (S := pqAtomicSig) (_root_.ReductionDsl.AtomicSort.pbytes 32)
      (word256ToBytes bv)).length < 2 ^ 64) hPow
  have hAnsLen : ∀ (bv : BitVec 256) (ss₂ ct₂ : Bytes),
      (ansBridgeReSamp pqKemCcaAnsBridge (pqBaseSampFn w hw0)).nativeAnsA (2 ^ 17)
        (Sum.inl (Sum.inl PTag.kemEncaps)) (x.1, word256ToBytes bv) (some (ss₂, ct₂)) →
      9 * ss₂.length + 1 + (9 * ct₂.length + 1) ≤ 2 ^ 17 := fun _ ss₂ ct₂ hA => by
    change (Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc
      (Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.pqKemCcaCodLay
        (Sum.inl (Sum.inl PTag.kemEncaps))) (some (ss₂, ct₂))).length ≤ 2 ^ 17 at hA
    have hEq := pqKemCcaAnsBridge.layEnc_ansBack (Sum.inl (Sum.inl PTag.kemEncaps))
      (x.1, word256ToBytes (0 : BitVec 256)) (some (ss₂, ct₂))
    change Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc
      (Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire.pqKemCcaCodLay
        (Sum.inl (Sum.inl PTag.kemEncaps))) (some (ss₂, ct₂)) =
      BitCodec.encode (some (ss₂, ct₂) : Option (Bytes × Bytes)) at hEq
    rw [hEq] at hA
    change (true :: (BitCodec.encode ss₂ ++ BitCodec.encode ct₂)).length ≤ 2 ^ 17 at hA
    rw [List.length_cons, List.length_append,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len] at hA
    omega
  have hOpFitEq : ∀ (m : ℕ+) (a b : Bytes), a.length ≤ 2 ^ 17 → b.length ≤ 2 ^ 17 →
      Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
        (pqAtomicOps.ioW (.pbytesEq m m) (a, b) + 1)) := fun m a b ha hb => by
    have hIo : pqAtomicOps.ioW (.pbytesEq m m) (a, b) ≤ 2 ^ 16 := by
      simp only [_root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io,
        _root_.ReductionDsl.AtomicSort.io]
      omega
    have hK : Computational.Proofs.WordRAM.Compile.Interface.opFitsK = 16 := rfl
    have hMul : 16 * w * (pqAtomicOps.ioW (.pbytesEq m m) (a, b) + 1) ≤ 16 * 192 * (2 ^ 16 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    rw [hK]
    exact lt_of_lt_of_le (by omega : 16 * w * (pqAtomicOps.ioW (.pbytesEq m m) (a, b) + 1) < 2 ^ 64) hPow
  have hOpFitBv : ∀ bv : BitVec 256,
      Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
        (pqAtomicOps.ioW .bv256ToPbytes32 bv + 1)) := fun bv => by
    have hIo : pqAtomicOps.ioW .bv256ToPbytes32 bv ≤ 16 := by
      simp [_root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io,
        _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval, word256ToBytes]
    have hK : Computational.Proofs.WordRAM.Compile.Interface.opFitsK = 16 := rfl
    have hMul : 16 * w * (pqAtomicOps.ioW .bv256ToPbytes32 bv + 1) ≤ 16 * 192 * 17 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    rw [hK]
    exact lt_of_lt_of_le (by omega : 16 * w * (pqAtomicOps.ioW .bv256ToPbytes32 bv + 1) < 2 ^ 64) hPow
  simp only [ctCollCR, ctCollC, reSampC, compFitsW, Expr.eval, Env.get,
    Computational.Proofs.WordRAM.Compile.Interface.exprFitsW,
    Computational.Proofs.WordRAM.Compile.Interface.ValFitsW]
  refine ⟨⟨trivial, fun bv _ => hBvFit bv⟩, fun bv _ => ⟨hBvFit bv, ?_⟩⟩
  refine ⟨⟨⟨trivial, ⟨trivial, hW256Fit bv, hOpFitBv bv⟩⟩, fun res hres => ?_⟩, fun res hres => ?_⟩
  · cases res with
    | none => trivial
    | some p =>
        rcases p with ⟨ss₂, ct₂⟩
        have hL := hAnsLen bv ss₂ ct₂ hres
        refine ⟨?_, ?_⟩
        · change (BitCodec.encode ss₂).length < 2 ^ w
          rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
          exact lt_of_lt_of_le (by omega : 9 * ss₂.length + 1 < 2 ^ 64) hPow
        · change (BitCodec.encode ct₂).length < 2 ^ w
          rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
          exact lt_of_lt_of_le (by omega : 9 * ct₂.length + 1 < 2 ^ 64) hPow
  · have hA := mem_gsupp_query hres
    refine ⟨?_, trivial, ?_⟩
    · cases res with
      | none => trivial
      | some p =>
          rcases p with ⟨ss₂, ct₂⟩
          have hL := hAnsLen bv ss₂ ct₂ hA
          refine ⟨?_, ?_⟩
          · change (BitCodec.encode ss₂).length < 2 ^ w
            rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
            exact lt_of_lt_of_le (by omega : 9 * ss₂.length + 1 < 2 ^ 64) hPow
          · change (BitCodec.encode ct₂).length < 2 ^ w
            rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
            exact lt_of_lt_of_le (by omega : 9 * ct₂.length + 1 < 2 ^ 64) hPow
    · cases res with
      | none =>
          exact ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩
      | some p =>
          rcases p with ⟨ss₂, ct₂⟩
          have hL := hAnsLen bv ss₂ ct₂ hA
          refine ⟨⟨⟨trivial, trivial⟩, trivial, hOpFitEq 1568 ct₂ x.2.1 (by omega) (by omega)⟩, ?_⟩
          split_ifs
          · exact ⟨⟨⟨trivial, trivial⟩, trivial, hOpFitEq 32 ss₂ x.2.2 (by omega) (by omega)⟩, trivial⟩
          · exact ⟨⟨trivial, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩

private theorem pqEMF_opX_le (w : ℕ) (hw : 64 ≤ w) (o : AtomicPureOp) (ho : pqMFOpB o = true)
    (v : (pqAtomicOps.dom o).denote) :
    (pqEMF w).opX o v ≤ 1377 * pqAtomicOps.cost o + 1377 *
      Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w o v := by
  have hOk := Computational.Proofs.WordRAM.Compile.PqMFTable.pqEMF_opTableOKSize w hw
  have hCov := Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB_covers w hw o ho
  exact hOk o hCov v

/-- Explicit per-input extra-time bound for `ctCollCR w hw`. -/
@[expose] def ctCollX (w : ℕ) (ρ : Env [kemInT]) : ℕ :=
  let x : Bytes × Bytes × Bytes := ρ.get .zero
  49 * (9 * x.1.length + 310) + 68 * 2 ^ 17 + w + 14306 +
    1377 * (pqAtomicOps.cost .bv256ToPbytes32 + 64 +
      pqAtomicOps.cost (.pbytesEq 1568 1568) + (x.2.1.length / w + 1) +
      pqAtomicOps.cost (.pbytesEq 32 32) + (x.2.2.length / w + 1)) + 100

private theorem ctCollX_le_max (w : ℕ) (hw : RAMWordWindow w) (x : Bytes × Bytes × Bytes)
    (hx : (BitCodec.encode x).length ≤ ramWireMin) :
    ctCollX w (.cons x .nil) ≤ ctCollXMax := by
  have hw64 : 64 ≤ w := hw.1
  have hw192 : w ≤ 192 := hw.2
  have hEncX : (BitCodec.encode x).length =
      9 * x.1.length + 1 + (9 * x.2.1.length + 1 + (9 * x.2.2.length + 1)) := by
    rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len x,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len x.2,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
      Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
  have hMin : ramWireMin = 2 ^ 16 := rfl
  have hL1 : x.1.length ≤ 7282 := by omega
  have hL2 : x.2.1.length / w ≤ 114 := by
    have : x.2.1.length ≤ 7282 := by omega
    exact le_trans (Nat.div_le_div_right this)
      (le_trans (Nat.div_le_div_left hw64 (by decide)) (by decide))
  have hL3 : x.2.2.length / w ≤ 114 := by
    have : x.2.2.length ≤ 7282 := by omega
    exact le_trans (Nat.div_le_div_right this)
      (le_trans (Nat.div_le_div_left hw64 (by decide)) (by decide))
  have hC1 : AtomicPureOp.cost 0 .bv256ToPbytes32 ≤ 64 := by decide
  have hC2 : AtomicPureOp.cost 0 (.pbytesEq 1568 1568) ≤ 3200 := by decide
  have hC3 : AtomicPureOp.cost 0 (.pbytesEq 32 32) ≤ 64 := by decide
  change 49 * (9 * x.1.length + 310) + 68 * 2 ^ 17 + w + 14306 +
      1377 * (AtomicPureOp.cost 0 .bv256ToPbytes32 + 64 +
        AtomicPureOp.cost 0 (.pbytesEq 1568 1568) + (x.2.1.length / w + 1) +
        AtomicPureOp.cost 0 (.pbytesEq 32 32) + (x.2.2.length / w + 1)) + 100 ≤ ctCollXMax
  unfold ctCollXMax
  omega

private theorem ctCollCR_compXB (w : ℕ) (hw : RAMWordWindow w) :
    CompXB
      (ctCollAns w (by have := hw.1; omega))
      (pqEMF w)
      (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w
        (by have := hw.1; omega) (pqBaseSampFn w (by have := hw.1; omega)) rfl
        (pqKemCcaQuerySer (by have := hw.1; omega)) (2 ^ 17))
      (ctCollCR w hw) (ctCollX w) := by
  have hw0 : 0 < w := by have := hw.1; omega
  have hw64 : 64 ≤ w := hw.1
  let I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)
  let E := pqEMF w
  let EC := Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0
    (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17)
  let Ans := ctCollAns w hw0
  have hSampX : ∀ s x, EC.sampX s x = 6 := fun s x =>
    pqECNatReSamp_sampX w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17) s x
  have hOpBv : ∀ bv : BitVec 256,
      E.opX .bv256ToPbytes32 bv ≤ 1377 * pqAtomicOps.cost .bv256ToPbytes32 + 1377 * 64 := by
    intro bv
    have h := pqEMF_opX_le w hw64 .bv256ToPbytes32 rfl bv
    have hSz : Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w .bv256ToPbytes32 bv ≤ 64 := by
      simp [Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz, _root_.ReductionDsl.Ops.ioW,
        _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval,
        word256ToBytes]
    exact le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left 1377 hSz) _)
  have hOpEq : ∀ (m : ℕ+) (a b : Bytes),
      E.opX (.pbytesEq m m) (a, b) ≤
        1377 * pqAtomicOps.cost (.pbytesEq m m) + 1377 * (b.length / w + 1) := by
    intro m a b
    have h := pqEMF_opX_le w hw64 (.pbytesEq m m) rfl (a, b)
    have hSz : Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w (.pbytesEq m m) (a, b) ≤
        b.length / w + 1 := by
      simp only [Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz]
      exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.min_le_right _ _)) 1
    exact le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left 1377 hSz) _)
  have hQryX : ∀ (pk : Bytes) (bv : BitVec 256),
      EC.queryX (Sum.inl (Sum.inl PTag.kemEncaps)) (pk, word256ToBytes bv) ≤
        49 * (9 * pk.length + 310) + 68 * 2 ^ 17 + w + 14306 := by
    intro pk bv
    have hQ := Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp_queryX_bits_le
      w hw0 (pqBaseSampFn w hw0) rfl (pqKemCcaQuerySer hw0) (2 ^ 17)
      (Sum.inl (Sum.inl PTag.kemEncaps)) (pk, word256ToBytes bv)
    have hLenQ : (BitCodec.encode (pqKemCcaAnsBridge.toQ
        (Sum.inl (Sum.inl PTag.kemEncaps)) (pk, word256ToBytes bv))).length ≤ 9 * pk.length + 310 := by
      change (BitCodec.encode (Sum.inl (SignalPqxdh.PrimQuery.kemEncaps pk (word256ToBytes bv)) :
        (primSpec + kemCcaSpec).Domain)).length ≤ 9 * pk.length + 310
      rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len]
      have hW32 : (word256ToBytes bv).length = 32 := by simp [word256ToBytes]
      change 1 + (BitCodec.encode (8 : ℕ) ++ BitCodec.encode pk ++
        BitCodec.encode (word256ToBytes bv)).length ≤ 9 * pk.length + 310
      rw [List.length_append, List.length_append,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
        Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len, hW32]
      have h8 : (BitCodec.encode (8 : ℕ)).length ≤ 16 := by
        rw [Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_eq]
        have hN := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.natToBits_len_le 8
        have hL : Nat.log 2 (8 + 1) ≤ 4 := by decide
        omega
      omega
    have hMul := Nat.mul_le_mul_left 49 hLenQ
    exact le_trans hQ (by omega)
  -- Assemble `CompXB` bottom-up along `ctCollCR`
  have hRandBool : ∀ {Γ : List (Ty pqAtomicSig)},
      CompXB (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) Ans E EC
        (.bind (.sample (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0)) UniformSamplerTag.bool .unit)
          (.ret (.pair (.var .zero) .unit)))
        (fun _ => 6) := fun {Γ} =>
    .bind _ _ (fun _ => 6) (fun _ => 0) (fun _ => 6)
      (CompXB.sample (A := Ans) (E := E) (EC := EC) (s := (UniformSamplerTag.bool : I.smp.Samp))
        .unit (fun _ => 6) (fun ρ => by
          have h0 : Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra E
              (Expr.unit (O := pqAtomicOps) (Γ := Γ)) ρ = 0 := rfl
          have h1 : EC.sampX (UniformSamplerTag.bool : I.smp.Samp)
              ((Expr.unit (O := pqAtomicOps) (Γ := Γ)).eval ρ) = 6 := hSampX _ _
          change Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra E
              (Expr.unit (O := pqAtomicOps) (Γ := Γ)) ρ +
              EC.sampX (UniformSamplerTag.bool : I.smp.Samp)
                ((Expr.unit (O := pqAtomicOps) (Γ := Γ)).eval ρ) ≤ 6
          omega))
      (CompXB.ret (A := Ans) (E := E) (EC := EC) _ (fun _ => 0) (fun ρ => by
        simp [Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra]))
      (fun _ => ⟨le_rfl, fun _ _ => by omega⟩)
  let Γ1 : List (Ty pqAtomicSig) := [_root_.ReductionDsl.BV256, kemInT]
  let Γ2 : List (Ty pqAtomicSig) := [.opt (.prod (PB 32) (PB 1568)), _root_.ReductionDsl.BV256, kemInT]
  let Γ3 : List (Ty pqAtomicSig) := [.prod (PB 32) (PB 1568), .opt (.prod (PB 32) (PB 1568)), _root_.ReductionDsl.BV256, kemInT]
  have hGet0 : ∀ {a : Ty pqAtomicSig} {Γ' : List (Ty pqAtomicSig)} (x : a.denote) (ρ : Env Γ'),
      (Env.cons x ρ).get .zero = x := fun _ _ => rfl
  have hGetS : ∀ {a b : Ty pqAtomicSig} {Γ' : List (Ty pqAtomicSig)} (x : a.denote) (ρ : Env Γ')
      (v : _root_.ReductionDsl.Var Γ' b), (Env.cons x ρ).get (.succ v) = ρ.get v := fun _ _ _ => rfl
  simp only [ctCollCR, ctCollC, reSampC]
  refine .bind _ _ (fun _ => 6)
    (fun (ρ : Env Γ1) => ctCollX w (.cons (t := kemInT) (ρ.get (.succ .zero)) .nil) - 6)
    (ctCollX w)
    (CompXB.sample (A := Ans) (E := E) (EC := EC)
      (s := (UniformSamplerTag.base AtomicBaseUnif.bv256 : I.smp.Samp)) .unit (fun _ => 6) (fun ρ => by
        have h0 : Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra E
            (Expr.unit (O := pqAtomicOps) (Γ := [kemInT])) ρ = 0 := rfl
        have h1 : EC.sampX (UniformSamplerTag.base AtomicBaseUnif.bv256 : I.smp.Samp)
            ((Expr.unit (O := pqAtomicOps) (Γ := [kemInT])).eval ρ) = 6 := hSampX _ _
        change Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra E
            (Expr.unit (O := pqAtomicOps) (Γ := [kemInT])) ρ +
            EC.sampX (UniformSamplerTag.base AtomicBaseUnif.bv256 : I.smp.Samp)
              ((Expr.unit (O := pqAtomicOps) (Γ := [kemInT])).eval ρ) ≤ 6
        omega))
    ?_ (fun ρ => ⟨by simp only [ctCollX]; omega, fun _ _ => by
      simp only [ctCollX, hGetS, hGet0]; omega⟩)
  refine .bind _ _
    (fun (ρ : Env Γ1) =>
      1377 * pqAtomicOps.cost .bv256ToPbytes32 + 1377 * 64 +
        (49 * (9 * (ρ.get (.succ .zero)).1.length + 310) + 68 * 2 ^ 17 + w + 14306))
    (fun (ρ : Env Γ2) =>
      1377 * pqAtomicOps.cost (.pbytesEq 1568 1568) + 1377 * ((ρ.get (.succ (.succ .zero))).2.1.length / w + 1) +
        (1377 * pqAtomicOps.cost (.pbytesEq 32 32) + 1377 * ((ρ.get (.succ (.succ .zero))).2.2.length / w + 1) + 6))
    (fun (ρ : Env Γ1) => ctCollX w (.cons (t := kemInT) (ρ.get (.succ .zero)) .nil) - 6)
    (CompXB.query (A := Ans) (E := E) (EC := EC) (Sum.inl (Sum.inl PTag.kemEncaps)) _ _ (fun (ρ : Env Γ1) => by
      have h1 := hOpBv (ρ.get .zero)
      have h2 := hQryX (ρ.get (.succ .zero)).1 (ρ.get .zero)
      change 0 + (0 + E.opX .bv256ToPbytes32 (ρ.get .zero)) +
        EC.queryX (Sum.inl (Sum.inl PTag.kemEncaps))
          ((ρ.get (.succ .zero)).1, word256ToBytes (ρ.get .zero)) ≤ _
      omega))
    (CompXB.caseOpt (A := Ans) (E := E) (EC := EC) (.var .zero) _ _ (fun _ => 6)
      (fun (ρ : Env Γ3) =>
        1377 * pqAtomicOps.cost (.pbytesEq 1568 1568) + 1377 * ((ρ.get (.succ (.succ (.succ .zero)))).2.1.length / w + 1) +
          (1377 * pqAtomicOps.cost (.pbytesEq 32 32) + 1377 * ((ρ.get (.succ (.succ (.succ .zero)))).2.2.length / w + 1) + 6))
      _
      hRandBool
      (CompXB.ite (A := Ans) (E := E) (EC := EC) _ _ _
        (fun (ρ : Env Γ3) => 1377 * pqAtomicOps.cost (.pbytesEq 32 32) + 1377 * ((ρ.get (.succ (.succ (.succ .zero)))).2.2.length / w + 1))
        (fun _ => 6)
        _
        (CompXB.ret (A := Ans) (E := E) (EC := EC) _ _ (fun (ρ : Env Γ3) => by
          have h1 := hOpEq 32 (ρ.get .zero).1 (ρ.get (.succ (.succ (.succ .zero)))).2.2
          change (0 + 0 + E.opX (.pbytesEq 32 32) ((ρ.get .zero).1, (ρ.get (.succ (.succ (.succ .zero)))).2.2)) + 0 ≤ _
          omega))
        hRandBool
        (fun (ρ : Env Γ3) => by
          have h1 := hOpEq 1568 (ρ.get .zero).2 (ρ.get (.succ (.succ (.succ .zero)))).2.1
          exact Nat.add_le_add
            (by dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra, Expr.eval]
                rw [Nat.zero_add]
                exact h1)
            (by split_ifs
                · exact Nat.le_add_right _ 6
                · exact Nat.le_add_left 6 _)))
      (fun (ρ : Env Γ2) => by
        dsimp only [Computational.Proofs.WordRAM.Compile.ExprCompile.exprExtra, Expr.eval]
        cases ρ.get .zero
        · simp only [Option.elim]; omega
        · simp only [Option.elim, hGetS]; omega))
    (fun (ρ : Env Γ1) => by
      refine ⟨?_, fun _ _ => ?_⟩
      · simp only [ctCollX, hGet0]
        generalize (ρ.get (.succ .zero)).2.1.length / w = e1
        generalize (ρ.get (.succ .zero)).2.2.length / w = e2
        omega
      · simp only [ctCollX, hGetS, hGet0]
        generalize (ρ.get (.succ .zero)).2.1.length / w = e1
        generalize (ρ.get (.succ .zero)).2.2.length / w = e2
        omega)

private theorem main_ramRunHaltsAt_of_reloc {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {ansBudget : spec.Domain → ℕ} {p : RAMProgram r}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt spec w p maxTime Q S
        ansBudget memOK post fuel c →
      MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _, h => h
  | fuel + 1, _, ⟨ht, hq, hs, hm, hpre, hstep⟩ =>
      ⟨ht, hq, hs, hm, hpre, fun st hst => by
        have h := hstep st hst
        cases st with
        | fault => exact h
        | next c' => exact main_ramRunHaltsAt_of_reloc spec h
        | halt out c' => exact h⟩

private theorem ramLoad_empty_touched_card_le {r w : ℕ} (hw0 : 0 < w) (bs : List Bool)
    {c₀ : RAMCfg r} (hLoad : ramLoad w (RAMSnapshot.empty r) bs = some c₀) :
    c₀.touched.card ≤ bs.length + 1 := by
  unfold ramLoad at hLoad; dsimp only at hLoad
  split_ifs at hLoad with hF
  injection hLoad with hEq; subst hEq
  simp only [RAMSnapshot.empty, Finset.empty_union, Finset.card_range]
  have hP := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw0 bs
  have hW := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w bs.length
  omega

/-- **Universal native Word-RAM membership for `ctCollNat w hw`** across all `T ≥ 2 ^ 26` and
`D ≥ 2 ^ 24` (`RAMWordWindow w`: `64 ≤ w ≤ 192`). -/
theorem ctCollNat_nativeRAMWithin (w : ℕ) (hw : RAMWordWindow w)
    {T D : ℕ} (hT : 2 ^ 26 ≤ T) (hD : 2 ^ 24 ≤ D) :
    KemIndCcaNativeRAMWithin w T D (ctCollNat w hw) := by
  refine kemIndCcaNativeRAMWithin_mono ?_ hT hD
  have hw0 : 0 < w := by have := hw.1; omega
  have hw64 : 64 ≤ w := hw.1
  have hw192 : w ≤ 192 := hw.2
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  refine ⟨ctCollNatG w hw, ?_, fun pk ct ss _ => rfl⟩
  let f := pqBaseSampFn w hw0
  let I := reSampI pqKemCcaIface f
  let ws := (pqKemCcaWireSecW tightWidths).reSamp f
  let e := ws.wireIso
  let Ans : AnsPred I := ctCollAns w hw0
  let ansW := ansBudgetSum (W₁ := primSpec) (W₂ := kemCcaSpec) primAnsBudget kemCcaAnsBudget
  let p := ctCollProg w hw
  let T_ct := ctCollFuel w hw
  have hNE : ShortAnsNonemptyAt (primSpec + kemCcaSpec) ansW :=
    shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_kemCcaSpec
  let _ := ws.domCodec
  let _ := ws.pairCodec
  have hQOn : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueryCodeOKOn (O := pqAtomicOps)
      w RAMMacros.none sEnc Ans 35 (fun g => g = .inl (.inl PTag.kemEncaps))
      ((querySerReSamp (pqKemCcaQuerySer hw0) f).nativeQueryCode hw0 (2 ^ 17)) :=
    Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase.pqKemCca_reSamp_queryCodeOKOn_ans
      tightWidths f
      (A := Ans) (U := fun g => g = .inl (.inl PTag.kemEncaps))
      (fun g hg => by subst hg; trivial)
      (fun g hg _ _ => by subst hg; exact Iff.rfl)
      hw0 (lt_of_lt_of_le (by norm_num) hPow64)
  have hQIn : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn
      (fun g : I.Tag => g = .inl (.inl PTag.kemEncaps)) (ctCollCR w hw) := by
    exact ⟨trivial, rfl, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩
  have hGen :
      Computational.Proofs.WordRAM.Compile.CompCompile.GenOKC w RAMMacros.none sEnc Ans 35
        (compileComp w (pqEMF w)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f rfl
            (pqKemCcaQuerySer hw0) (2 ^ 17))
          (ctCollCR w hw))
        (compLen (pqEMF w)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f rfl
            (pqKemCcaQuerySer hw0) (2 ^ 17))
          (ctCollCR w hw))
        (compReq (pqEMF w)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f rfl
            (pqKemCcaQuerySer hw0) (2 ^ 17))
          (ctCollCR w hw))
        (ctCollX w) (ctCollCR w hw) := by
    exact asmCompileComp_okOn_on (pqEMF w)
      (atomicSampCodeR w hw0 rfl)
      ((querySerReSamp (pqKemCcaQuerySer hw0) f).nativeQueryCode hw0 (2 ^ 17))
      concreteCompMapCfmCode (fun g => g = .inl (.inl PTag.kemEncaps))
      (pqEMF_extOKOn_opB w 35 hw64 (by omega) RAMMacros.none)
      (atomicSampCodeR_ok35' (I := I) (w := w) (A := Ans) hw64 rfl)
      hQOn
      (concreteCompMapCfmCode_ok le_rfl)
      (by omega) (by omega)
      (ctCollCR_compXB w hw)
      (compOps_of_compOpsB pqMFOpB (ctCollCR w hw) (ctCollCR_opsB w hw))
      hQIn
  have hPA :
      ∀ g x y, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y := by
    intro g x y hSh
    rcases g with (g₁ | g₂) | g₃
    · unfold ShortAnsAt at hSh
      have hAnsEq : (ansW ∘ e.toQ) ⟨.inl (.inl g₁), x⟩ = 2 ^ 17 := by
        dsimp only [Function.comp, ansW]
        rw [← pqChalAnsBudget_eq_kemCca]
        cases g₁ <;> rfl
      rw [hAnsEq] at hSh
      have hPair :
          (BitCodec.encode (⟨⟨.inl (.inl g₁), x⟩, y⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length =
          (BitCodec.encode (⟨.inl (.inl g₁), x⟩ : (wireSpec I).Domain)).length +
            (Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc
              ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay (.inl (.inl g₁))) y).length := by
        change (BitCodec.encode (⟨pqKemCcaAnsBridge.toQ (.inl (.inl g₁)) x,
          pqKemCcaAnsBridge.ansFwd (.inl (.inl g₁)) x y⟩ :
          Σ q : (primSpec + kemCcaSpec).Domain, (primSpec + kemCcaSpec).Range q)).length = _
        rw [pqKemCcaAnsBridge.sigma_split, List.length_append]
        congr 1
        have hL := pqKemCcaAnsBridge.layEnc_ansBack (.inl (.inl g₁)) x
          (pqKemCcaAnsBridge.ansFwd (.inl (.inl g₁)) x y)
        rw [pqKemCcaAnsBridge.back_fwd (.inl (.inl g₁)) x y] at hL
        exact congrArg List.length hL.symm
      change (Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc
        ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay (.inl (.inl g₁))) y).length ≤ 2 ^ 17
      omega
    · trivial
    · unfold ShortAnsAt at hSh
      have hAnsEq : (ansW ∘ e.toQ) ⟨.inr g₃, x⟩ = 2 ^ 17 := by
        dsimp only [Function.comp, ansW]
        rw [← pqChalAnsBudget_eq_kemCca]
        cases g₃; rfl
      rw [hAnsEq] at hSh
      have hPair :
          (BitCodec.encode (⟨⟨.inr g₃, x⟩, y⟩ : Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length =
          (BitCodec.encode (⟨.inr g₃, x⟩ : (wireSpec I).Domain)).length +
            (Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc
              ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay (.inr g₃)) y).length := by
        change (BitCodec.encode (⟨pqKemCcaAnsBridge.toQ (.inr g₃) x,
          pqKemCcaAnsBridge.ansFwd (.inr g₃) x y⟩ :
          Σ q : (primSpec + kemCcaSpec).Domain, (primSpec + kemCcaSpec).Range q)).length = _
        rw [pqKemCcaAnsBridge.sigma_split, List.length_append]
        congr 1
        have hL := pqKemCcaAnsBridge.layEnc_ansBack (.inr g₃) x
          (pqKemCcaAnsBridge.ansFwd (.inr g₃) x y)
        rw [pqKemCcaAnsBridge.back_fwd (.inr g₃) x y] at hL
        exact congrArg List.length hL.symm
      change (Computational.Proofs.WordRAM.Native.Layout.layEnc sEnc
        ((ansBridgeReSamp pqKemCcaAnsBridge f).codLay (.inr g₃)) y).length ≤ 2 ^ 17
      omega
  have hTgtBase :
      TargetRAMWithin (primSpec + kemCcaSpec) w ramWireMin ansW T_ct 1 (2 ^ 24) (ctCollNatG w hw) := by
    refine ⟨ramWireMin + 1 + T_ct, numRegs, p, false, ctCollProg_bits_le w hw, fun x hx => ?_⟩
    have hFitX : Fits w (BitCodec.encode x).length :=
      lt_of_le_of_lt hx (lt_of_lt_of_le (by unfold ramWireMin; norm_num) hPow64)
    have hReqLe :
        compReq (pqEMF w)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f rfl
            (pqKemCcaQuerySer hw0) (2 ^ 17))
          (ctCollCR w hw) ≤ ctCollRoom := by
      have h1 := compReq_pqECNatReSamp_le_nodes (cap := 2 ^ 17) hw64 f rfl (pqKemCcaQuerySer hw0) (ctCollCR w hw)
      have h2 := ctCollCR_compNodes_le w hw
      exact h1.trans ((Nat.mul_le_mul_left 7 h2).trans (by unfold ctCollRoom; omega))
    have hBoolTime : ∀ b : Bool, 5 + (boolSer w).time b + 5 ≤ ctCollTS := by
      intro b
      unfold boolSer ctCollTS
      have h := flatSer_time_le (S := pqAtomicSig) hw0
        Computational.Proofs.WordRAM.Native.PqPhaseLaySer.regLen_ge13 .bool trivial trivial [] b
      have hWE : (_root_.ReductionDsl.Ty.bool.wordEnc (S := pqAtomicSig) w b).length = 1 := by
        cases b <;> rfl
      have hN : Computational.Proofs.WordRAM.DslBitCodecProofs.tyNodes (S := pqAtomicSig) .bool = 1 := rfl
      rw [hWE, hN] at h
      simp only [List.length_nil] at h
      omega
    let tB := 35 * (ctCollCR w hw).cost + ctCollXMax
    let hp_init := ctCollHB + (ctCollTD + tB)
    have hDs := Computational.Proofs.WordRAM.Compile.CompileCodec2.desSerOK_of_V
      (Computational.Proofs.WordRAM.Native.PqPhaseCodecAt.natDesSerOK_initVR_at
        (I := I) (w := w) (σ := .unit) hw0 RAMMacros.none sEnc
        ctCollFB ctCollHB 3 ctCollRoom hp_init hp_init ctCollXMax
        (compLen (pqEMF w)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f rfl
            (pqKemCcaQuerySer hw0) (2 ^ 17))
          (ctCollCR w hw))
        tB ctCollTD ctCollTS kemInLay (layW_kemIn (by omega)) kemInLay_noList (boolSer w)
        (compileComp w (pqEMF w)
          (Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile.pqECNatReSamp w hw0 f rfl
            (pqKemCcaQuerySer hw0) (2 ^ 17))
          (ctCollCR w hw)
          (ctCollPC w hw).offs (ctCollPC w hw).dst (ctCollPC w hw).pre.length)
        (hGen.1 _ _ _) (fun bs b => bs = BitCodec.encode b) (fun _ => True) (fun _ => True)
        (fun _ _ => trivial)
        ⟨hw0, lt_of_lt_of_le (by
          have hC := ctCollCR_cost_le w hw
          dsimp [hp_init, tB, ctCollHB, ctCollTD, ctCollXMax, ctCollTS]; omega :
            hp_init + ctCollTS < 2 ^ 64) hPow64⟩
        ⟨by omega, by unfold ctCollHB; omega, by unfold ctCollFB ctCollRoom ctCollHB; omega⟩
        le_rfl le_rfl (x := x)
        (fun bs hEq => by
          rw [hEq, kemInLay_layEnc]
          have hM := ndesSlopeTD_mono (L := kemInLay) (w := w) hx
          refine le_trans hM ?_
          unfold ndesSlopeTD ctCollTD ramWireMin
          rw [kemInLay_laySlope, kemInLay_layConst]
          omega)
        (fun b _ => hBoolTime b)
        (fun v _ => boolSer_bits w [] v.1)
        (BitCodec.encode x)
        ⟨hFitX, by
          have hP := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw0 (BitCodec.encode x)
          have hW := Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w (BitCodec.encode x).length
          unfold ramWireMin at hx; unfold ctCollHB; omega⟩
        (kemInLay_layEnc x).symm (kemInLay_layOK x) (kemIn_valFitsW_of_fits x hFitX))
    have hOK : PhaseOK w RAMMacros.none sEnc Ans p T_ct (RAMSnapshot.empty numRegs)
        (BitCodec.encode x) (ctCollCR w hw) (.cons x .nil) id
        (fun pr z => pr.1 = BitCodec.encode z.1 ∧
          Computational.Proofs.WordRAM.Native.PqPhaseCodecAt.NatInvAt w sEnc
            ctCollHB hp_init hp_init .unit pr.2 z.2) :=
      phaseOK_of_genOKC hGen (ctCollPC w hw) hReqLe (RAMSnapshot.empty numRegs)
        (BitCodec.encode x) (.cons x .nil) (ctCollX_le_max w hw x hx) id _ hDs
        (ctCollCR_compFitsW w hw x hx)
    -- 1. `RAMPhaseHaltsStepAt` via `phaseOK_where_halts_queries` + `ramRunWithin_touched_card_le`
    have hLoadEq : ∃ c₀, ramLoad w (RAMSnapshot.empty numRegs) (BitCodec.encode x) = some c₀ := by
      obtain ⟨c₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := hOK
      exact ⟨c₀, hL⟩
    obtain ⟨c₀, hLoad⟩ := hLoadEq
    have hc0Card : c₀.touched.card ≤ ramWireMin + 1 :=
      le_trans (ramLoad_empty_touched_card_le hw0 (BitCodec.encode x) hLoad) (by omega)
    have hc0Time : c₀.time = 0 := Computational.Proofs.WordRAM.Compile.PhaseSim.ramLoad_time hLoad
    have hHaltsStep : RAMPhaseHaltsStepAt (primSpec + kemCcaSpec) w p T_ct 1
        (ramWireMin + 1 + T_ct) ansW (fun _ => True)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) := by
      refine ⟨c₀, hLoad, main_ramRunHaltsAt_of_reloc (primSpec + kemCcaSpec)
        (ramRunHaltsAt_of_supportAnsAt (primSpec + kemCcaSpec) hNE
          (fun _ _ => trivial) fun o ho => ?_)⟩
      have hoPhase : o ∈ supportAnsAt (spec := primSpec + kemCcaSpec) ansW
          (ramRunPhase (spec := primSpec + kemCcaSpec) w RAMMacros.none p T_ct
            (RAMSnapshot.empty numRegs) (BitCodec.encode x)) := by
        unfold ramRunPhase; rw [hLoad]; exact ho
      rw [supportAnsAt_eq_supportWhere,
        Computational.Proofs.WordRAM.Session.WireTransport.ramRunPhase_transport e] at hoPhase
      have hoI := supportWhere_wireIso_subset e
        (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (ShortAnsAt (primSpec + kemCcaSpec) ansW)
        (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).mp ha) _ hoPhase
      obtain ⟨out, c_end, rfl, ht, hq, v, -, hRel⟩ :=
        phaseOK_where_halts_queries w RAMMacros.none sEnc Ans p T_ct (RAMSnapshot.empty numRegs)
          (BitCodec.encode x) (ctCollCR w hw) (.cons x .nil) id _ hOK
          (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o hoI
      have hCard := (ramRunWithin_touched_card_le p T_ct c₀
        (Computational.Proofs.WordRAM.Link.NativePhaseReloc.supportAnsAt_subset_support _ _ ho)).1
      have hDec : ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem) := by
        refine ⟨v.1, [], ?_⟩
        dsimp only at hRel
        rw [hRel.1]
        simpa using Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.dec_enc lawfulBitCodec_bool v.1 []
      exact ⟨out, c_end, rfl, ht, le_trans hq (ctCollCR_queries_le w hw),
        by omega, hDec, trivial⟩
    -- 2. `eqOnAnsAt` via `phaseOK_coup` + `Coup.eq`
    have hEqAns : eqOnAnsAt ansW (evalOracleRAM (spec := primSpec + kemCcaSpec) w RAMMacros.none p false T_ct x)
        (ctCollNatG w hw x) := by
      let implW := restrictAnsAt (spec := primSpec + kemCcaSpec) ansW
      let implI : QueryImpl (unifSpec + wireSpec I)
          (OracleComp (unifSpec + MainSecurity.specAnsAt (primSpec + kemCcaSpec) ansW)) :=
        implW ∘ₛ e.impl
      have hAnsIn : AnswersIn implI Ans := by
        intro g a y hy
        change y ∈ support (simulateQ implW (e.impl (.inr ⟨g, a⟩))) at hy
        dsimp only [e] at hy
        rw [WireIso.impl_inr, simulateQ_map] at hy
        change y ∈ support (e.ansBack ⟨g, a⟩ <$> simulateQ implW
          (liftM (OracleSpec.query (spec := unifSpec + (primSpec + kemCcaSpec))
            (.inr (e.toQ ⟨g, a⟩))))) at hy
        rw [simulateQ_query] at hy
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, support_map,
          Set.mem_image] at hy
        obtain ⟨a', ha', rfl⟩ := hy
        simp only [implW, restrictAnsAt, support_map, Set.mem_image] at ha'
        obtain ⟨⟨a'', ha''⟩, -, rfl⟩ := ha'
        exact hPA g a (e.ansBack ⟨g, a⟩ a'') ((shortAnsAt_wireIso_iff e ansW ⟨g, a⟩ a'').mp ha'')
      have hCoup := phaseOK_coup w RAMMacros.none sEnc Ans p T_ct (RAMSnapshot.empty numRegs)
        (BitCodec.encode x) (ctCollCR w hw) (.cons x .nil) id _ hOK implI hAnsIn
      have hCoupMap : Coup (· = ·)
          (OptionT.lift (simulateQ implI ((decodeOrDefault false ∘ Prod.fst) <$>
            evalRAMPhase (spec := wireSpec I) w RAMMacros.none p T_ct (RAMSnapshot.empty numRegs)
              (BitCodec.encode x))))
          (OptionT.lift (simulateQ implI (Prod.fst <$> wireEval (ctCollCR w hw) (.cons x .nil)))) := by
        obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoup
        refine ⟨(fun pq => (decodeOrDefault false pq.1.1, pq.2.1)) <$> J, ?_, ?_, ?_⟩
        · apply OptionT.ext
          have h1 : Prod.fst <$> ((fun pq : (List Bool × RAMSnapshot numRegs) × (Bool × Unit) =>
              (decodeOrDefault false pq.1.1, pq.2.1)) <$> J) =
              (decodeOrDefault false ∘ Prod.fst) <$> (Prod.fst <$> J) := by
            simp [Functor.map_map]
          rw [h1, hJ1]
          rw [OptionT.run_map, simulateQ_liftImpl, OptionT.run_lift, OptionT.run_lift, simulateQ_map]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, Option.map_some]
        · apply OptionT.ext
          have h2 : Prod.snd <$> ((fun pq : (List Bool × RAMSnapshot numRegs) × (Bool × Unit) =>
              (decodeOrDefault false pq.1.1, pq.2.1)) <$> J) =
              Prod.fst <$> (Prod.snd <$> J) := by
            simp [Functor.map_map]
          rw [h2, hJ2]
          rw [OptionT.run_map, simulateQ_liftImpl, OptionT.run_lift, OptionT.run_lift, id_map,
            simulateQ_map]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, Option.map_some]
        · intro pq hpq
          simp only [OptionT.run_map, support_map, Set.mem_image] at hpq
          obtain ⟨o, hMem, hEq⟩ := hpq
          cases o with
          | none => simp at hEq
          | some pz =>
              rcases pz with ⟨pr, z⟩
              simp only [Option.map_some, Option.some.injEq] at hEq
              subst hEq
              have hOut := (hJR (pr, z) hMem).1
              dsimp only at hOut ⊢
              rw [hOut]
              unfold decodeOrDefault
              have hD := Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.dec_enc lawfulBitCodec_bool z.1 []
              simp only [List.append_nil] at hD
              rw [hD]
      have hLiftEq := congrArg OptionT.run (Coup.eq hCoupMap)
      have hSimEq :
          simulateQ implI ((decodeOrDefault false ∘ Prod.fst) <$>
            evalRAMPhase (spec := wireSpec I) w RAMMacros.none p T_ct (RAMSnapshot.empty numRegs)
              (BitCodec.encode x)) =
          simulateQ implI (Prod.fst <$> wireEval (ctCollCR w hw) (.cons x .nil)) := by
        have hLift := congrArg (fun m => (fun o : Option Bool => o.getD false) <$> m) hLiftEq
        simp only [OptionT.run_lift, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp, Option.getD_some, bind_pure] at hLift
        simpa only [map_eq_bind_pure_comp] using hLift
      have hEvalEq : evalOracleRAM (spec := primSpec + kemCcaSpec) w RAMMacros.none p false T_ct x =
          (decodeOrDefault false ∘ Prod.fst) <$>
            evalRAMPhase (spec := primSpec + kemCcaSpec) w RAMMacros.none p T_ct
              (RAMSnapshot.empty numRegs) (BitCodec.encode x) := by
        unfold evalOracleRAM evalRAMPhase
        rw [map_eq_bind_pure_comp, bind_assoc]
        refine bind_congr fun o => ?_
        cases o with
        | none => rfl
        | some pr =>
            dsimp only [Function.comp, decodeOrDefault]
            cases hDec : BitCodec.decode (α := Bool) pr.1 <;>
              simp [hDec, pure_bind, Function.comp, decodeOrDefault]
      unfold eqOnAnsAt
      rw [hEvalEq, evalRAMPhase_transport e, ← simulateQ_map, simulateQ_comp_eq]
      change simulateQ implI ((decodeOrDefault false ∘ Prod.fst) <$>
          evalRAMPhase (spec := wireSpec I) w RAMMacros.none p T_ct (RAMSnapshot.empty numRegs)
            (BitCodec.encode x)) =
        simulateQ implW (Prod.fst <$> simulateQ e.impl (wireEval (ctCollCR w hw) (.cons x .nil)))
      conv_rhs => rw [simulateQ_map, simulateQ_comp_eq, ← simulateQ_map]
      exact hSimEq
    exact ⟨hHaltsStep, hEqAns⟩
  exact Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase.targetRAMWithin_mono
    hTgtBase (ctCollFuel_le w hw) le_rfl le_rfl

/-- **Unconditional native Word-RAM upper bound on `hndlCtCollSpecAdv`:**
for every `RAMWordWindow w`, `T ≥ 2 ^ 26`, `D ≥ 2 ^ 24`, `q_prim ≥ 1`,
`KemIndCca P hndlCtCollSpecAdv ≤ InSecKemIndCca P w T D q_dec q_prim`. -/
theorem kemIndCca_hndlCtCollSpecAdv_le_inSec (P : Primitives)
    {w T D q_dec q_prim : ℕ} (hw : RAMWordWindow w)
    (hT : 2 ^ 26 ≤ T) (hD : 2 ^ 24 ≤ D) (hQ : 1 ≤ q_prim) :
    KemIndCca P hndlCtCollSpecAdv ≤ InSecKemIndCca P w T D q_dec q_prim := by
  rw [← kemIndCca_ctCollNat_eq P w hw]
  exact le_inSecKemIndCca
    ⟨ctCollNat_bounded w hw, Nat.zero_le q_dec, hQ⟩
    (ctCollNat_nativeRAMWithin w hw hT hD)

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CtCollNat
