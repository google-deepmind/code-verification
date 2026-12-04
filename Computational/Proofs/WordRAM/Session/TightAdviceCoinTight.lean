/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 -- proof-setup: allow-public-import relocTransducer1BitsCoinTight, relocTransducer2BitsCoinTight appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import CoinTopEnv, TopPrologue, SubSkel, AdvSubWhere, SubMatchesSkel, Coin1Spec, CoinPhaseQSpec, ambCoinEval1, coinPhaseCost appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, immCapC, bankSz appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import stageInCodeLen, stageUnitLen appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import StageInMode, stageInStepBound appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt, clsPredOne appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard -- proof-setup: allow-public-import GuardKind, GuardClass0Spec, CompGuardBudget, abortOnceCost appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import red1Len, red2Len appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import Red1CoinCap appears in public signatures
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Tight Site-Aware `closeCoin1` & `guardCloseCoin1` Closers (`TightAdviceCoinTight`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` `ReductionDsl` imports).

Upgrades the single-stage PRG closer (`BankedChainLinkers.closeCoin1` and
`SessPrimCapTargetGuard.guardCloseCoin1`) from the coarse `10000 * len` relocation bound to
`FlatSessionPrologueChain1.relocTransducer1BitsCoinTight` (`closeCoin1Prog_bits_tight`), enabling
standalone Session Lemma 2 (`SessionSecureAbstractAt (2 ^ 33) ℓ`) unconditionally even for
`hop2PrgRedK` (`red1Len ≤ 1,915,000`, whose legacy `10000`-slope bound is `19.98B` while its
site-aware `relocTransducer1BitsCoinTight` bound is `≤ 2.83B ≤ 8.5B = coin1_M2_I`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.TightAdviceCoinTight

open OracleComp OracleSpec
open _root_.CryptoVerification.E2E.RAM (SessionRAMReds sessionWireMin)
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMInstr RAMMacros RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot TargetRAMWithin TransducerWireSpec TwoStageRAMTransducer eqOnAnsAt
  evalOracleRAM natFieldBits ramProgramBits ramQueryPreOK ramRunHaltsAt restrictAnsAt wordsFor)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueChain1 (closeCoin1Prog_bits_tight
  relocPhaseBitsCoinTight relocTransducer1BitsCoinTight relocTransducer2BitsCoinTight)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom bankSz embStage hrChain
  hubBuf1Addr hubBuf2Addr immCapC rChain sBit sFuel1 stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (Coin1Spec CoinPhaseQSpec CoinTopEnv
  SubMatchesSkel SubSkel TopPrologue abortHaltCode abortHaltCode_progAllowed ambCoinEval1
  bootPreBody bootPreBody_length bootPreBody_progAllowed canonBoolHaltCode
  canonBoolHaltCode_length canonBoolHaltCode_progAllowed closeCoin1Prog closeCoin1ProgBody
  closeCoin1_prog_at15 coinPhaseCost coinQCallCode coinQCallCode_length coinQCallCode_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AdvSubWhere loadBoolForStageCode
  loadBoolForStageCode_length loadBoolForStageCode_progAllowed loadGQAtStageBankCode
  loadGQAtStageBankCode_length loadGQAtStageBankCode_progAllowed relocCallDispPC_bounds
  relocCallUnit_stage_length stageInCodeLen stageInCode_length stageUnitLen)
open Computational.Proofs.WordRAM.Link.BankedChainStep (StageInMode stageInCode
  stageInCode_progAllowed stageInStepBound)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt ValidCapTarget
  clsPredOne constBootHeader isProtectedCapReg linkRegs modeSpec_one not_isProtectedCapReg_fR
  queryDispatchCode queryDispatchLen regALen regOne regOutLen regZero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_length extractBoolBitCode_progAllowed primHubTailCode primHubTailCode_length
  primHubTailCode_progAllowed relocCallDispPC relocCallUnit relocCallUnit_progAllowed)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advHaltSitesAux
  advQuerySitesAux progAllowed_append)
open Computational.Proofs.WordRAM.Session.SessPrimCapTargetGuard (CompGuardBudget GuardClass0Spec
  GuardKind abortOnceCost guardSingleHubProg guardSingleHubProg_upgrade
  guardSingleHub_isQueryBoundP_one)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1CoinCap)

/-! ## §1. Arithmetic Bridges & Zeroed `hop2PrgRedK` Helper -/

private theorem advQH_len_le_coin {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)),
      (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, x :: rest => by
      have ih := advQH_len_le_coin (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega

private theorem relocPhaseBitsCoinTight_le_10000 {r₀ : ℕ} (p : RAMProgram r₀) :
    relocPhaseBitsCoinTight p ≤ ramProgramBits p + 10000 * p.length + 506 := by
  have hQH := advQH_len_le_coin 0 p
  unfold relocPhaseBitsCoinTight
  omega

/-- Every legacy `10000`-slope `Red1CoinCap` implies `relocTransducer1BitsCoinTight R ≤ capCoinI + 1518`. -/
theorem relocTransducer1BitsCoinTight_le_coinCap {capB capCoinI : ℕ} {R : OracleRAMTransducer}
    (h : Red1CoinCap capB capCoinI R) :
    relocTransducer1BitsCoinTight R ≤ capCoinI + 1518 := by
  have h1 := relocPhaseBitsCoinTight_le_10000 R.initP
  have h2 := relocPhaseBitsCoinTight_le_10000 R.handleP
  have h3 := relocPhaseBitsCoinTight_le_10000 R.finishP
  have hC := h.2
  unfold relocTransducer1BitsCoinTight
  unfold red1Bits red1Len at hC
  omega

/-- Single-phase identity relating `relocPhaseBitsCoinTight` to `relocPhaseBitsTight` + `117 * p.length`. -/
theorem relocPhaseBitsCoinTight_eq_tight_add {r : ℕ} (p : RAMProgram r) :
    relocPhaseBitsCoinTight p = relocPhaseBitsTight p + 117 * p.length := by
  unfold relocPhaseBitsCoinTight relocPhaseBitsTight
  omega

/-- Exact identity relating `relocTransducer1BitsCoinTight` to `relocTransducer1BitsTight` + `117 * red1Len`. -/
theorem relocTransducer1BitsCoinTight_le_of_reloc_and_len {R : OracleRAMTransducer} {cR cL : ℕ}
    (hR : relocTransducer1BitsTight R ≤ cR) (hL : red1Len R ≤ cL) :
    relocTransducer1BitsCoinTight R ≤ cR + 117 * cL := by
  have h1 := relocPhaseBitsCoinTight_eq_tight_add R.initP
  have h2 := relocPhaseBitsCoinTight_eq_tight_add R.handleP
  have h3 := relocPhaseBitsCoinTight_eq_tight_add R.finishP
  unfold relocTransducer1BitsCoinTight
  unfold relocTransducer1BitsTight at hR
  unfold red1Len at hL
  omega

/-- Exact identity relating `relocTransducer2BitsCoinTight` to `relocTransducer2BitsTight` + `117 * red2Len`. -/
theorem relocTransducer2BitsCoinTight_le_of_reloc_and_len {R : TwoStageRAMTransducer} {cR cL : ℕ}
    (hR : relocTransducer2BitsTight R ≤ cR) (hL : red2Len R ≤ cL) :
    relocTransducer2BitsCoinTight R ≤ cR + 117 * cL := by
  have h1 := relocPhaseBitsCoinTight_eq_tight_add R.initP
  have h2 := relocPhaseBitsCoinTight_eq_tight_add R.handlePreP
  have h3 := relocPhaseBitsCoinTight_eq_tight_add R.chDoneP
  have h4 := relocPhaseBitsCoinTight_eq_tight_add R.resumeP
  have h5 := relocPhaseBitsCoinTight_eq_tight_add R.handlePostP
  have h6 := relocPhaseBitsCoinTight_eq_tight_add R.finishP
  unfold relocTransducer2BitsCoinTight
  unfold relocTransducer2BitsTight at hR
  unfold red2Len at hL
  omega

/-- Trivial empty 1-stage transducer (used solely to mask `hop2PrgRedK` inside `SessRedsRelocCapsAt`
when `hop2PrgRedK` is bounded via the tighter site-aware `relocTransducer1BitsCoinTight`). -/
@[expose] def dummyEmptyRed1 : OracleRAMTransducer :=
  ⟨0, [], [], [], 0, 0, 0, []⟩

/-- `dummyEmptyRed1` satisfies any `Red1CoinCap` with caps `≥ 12`. -/
theorem dummyEmptyRed1_coinCap {capB capCoinI : ℕ} (hB : 12 ≤ capB) (hI : 12 ≤ capCoinI) :
    Red1CoinCap capB capCoinI dummyEmptyRed1 := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [red1Bits, red1Len, dummyEmptyRed1, ramProgramBits, natFieldBits,
      _root_.MainSecurity.natToBits, List.length_nil, List.map_nil, List.sum_nil]
    omega

/-- Replaces `R.spk.hop2PrgRedK` with `dummyEmptyRed1` while keeping all other `33` reductions
definitionally identical (`rfl`). -/
@[expose] def withZeroHop2Prg (R : SessionRAMReds) : SessionRAMReds :=
  { R with spk := { R.spk with hop2PrgRedK := fun _ => dummyEmptyRed1 } }

/-! ## §2. Tight Site-Aware `closeCoin1Tight` & `guardCloseCoin1Tight` -/

private theorem ramRunHaltsAt_mono_memOK {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (maxTime Q S : ℕ) (ansBudget : spec.Domain → ℕ)
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hMem : ∀ s, memOK₁ s → memOK₂ s)
    (post : List Bool → RAMSnapshot r → Prop) :
    ∀ fuel c, ramRunHaltsAt spec w p maxTime Q S ansBudget memOK₁ post fuel c →
      ramRunHaltsAt spec w p maxTime Q S ansBudget memOK₂ post fuel c
  | 0, _, h => h
  | fuel + 1, c, ⟨hT, hQ, hS, hM, hPre, hNext⟩ =>
      ⟨hT, hQ, hS, hMem _ hM,
       by
         unfold ramQueryPreOK at hPre ⊢
         cases hpc : p[c.pc]? with
         | none => trivial
         | some instr =>
             rw [hpc] at hPre
             cases instr with
             | query ptr len outR outLen =>
                 exact ⟨hPre.1, hPre.2.1, hMem _ hPre.2.2⟩
             | _ => trivial,
       fun st hst => by
         have hst' := hNext st hst
         cases st with
         | fault => exact hst'
         | next c' => exact ramRunHaltsAt_mono_memOK spec w p maxTime Q S ansBudget hMem post fuel c' hst'
         | halt out c' => exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, hMem _ hst'.2.2.2.1, hst'.2.2.2.2⟩⟩

private theorem ramPhaseHaltsStepAt_mono_memOK {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r) (T Q S : ℕ) (ansBudget : spec.Domain → ℕ)
    {memOK₁ memOK₂ : Finset ℕ → Prop} (hMem : ∀ s, memOK₁ s → memOK₂ s)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool)
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK₁ post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK₂ post snap bs := by
  obtain ⟨c₀, hLoad, hRun⟩ := h
  exact ⟨c₀, hLoad, ramRunHaltsAt_mono_memOK spec w p T Q S ansBudget hMem post T c₀ hRun⟩

/-- **Tight site-aware unguarded `closeCoin1Tight`:** exact counterpart of
`BankedChainLinkers.closeCoin1` using `closeCoin1Prog_bits_tight`
(`relocTransducer1BitsCoinTight R` in place of `10000 * len`). -/
theorem closeCoin1Tight {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec ιP} {S₀ : OracleSpec ι₀} {G_in : OracleSpec ιG} {T : OracleSpec ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ : S₀.Domain → ℕ}
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE : ShortAnsNonemptyAt S₀ bS₀)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hProgLenSmall : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35)
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      relocTransducer1BitsCoinTight R +
      500 * stageInCodeLen w inMode + 500 * (527 + 2 * cBase) + 500
    ∃ g : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
      (∀ rc, IsQueryBoundP (g rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀ T_linked q_prim D_linked g ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel) := by
  intro cBase cInit cStep cFin T_linked D_linked
  obtain ⟨hSyn, _, hMain⟩ :=
    closeCoin1_prog_at15 CE j G_geom hNE prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hFitQPrim hCallersFit
      hProgLenSmall hQBPrim
  have hBits : ramProgramBits (closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim) +
      (BitCodec.encode false).length ≤ D_linked :=
    closeCoin1Prog_bits_tight CE j G_geom prol skel R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin
      S q_prim hCallersFit hProgLenSmall
  refine ⟨_, hSyn, ⟨15 * bankSz w, linkRegs rChain r_A,
    closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim, false, hBits, fun rc _ => ?_⟩,
    fun rc _ => (hMain rc).2⟩
  exact ⟨ramPhaseHaltsStepAt_mono_memOK S₀ w _ _ _ _ bS₀ (fun _ _ => trivial) _ _ _ (hMain rc).1,
    rfl⟩

/-- **Tight site-aware guarded `guardCloseCoin1Tight`:** exact counterpart of
`SessPrimCapTargetGuard.guardCloseCoin1` using `closeCoin1Prog_bits_tight`
(`relocTransducer1BitsCoinTight R` in place of `10000 * len`). -/
theorem guardCloseCoin1Tight {ιP ι₀ ιG ιT : Type}
    {Prim : OracleSpec.{0, 0} ιP} {S₀ : OracleSpec.{0, 0} ι₀}
    {G_in : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec G_in.Domain] [BitCodec (Σ q : G_in.Domain, G_in.Range q)]
    {bPrim : Prim.Domain → ℕ} {bS₀ bS₀_head : S₀.Domain → ℕ}
    (kind : GuardKind) {ℓ kPt qLenMax B₀ : ℕ} {Pt : Type} [BitCodec Pt]
    {isScanned : S₀.Domain → Bool}
    (hSpec : GuardClass0Spec S₀ bS₀ bS₀_head kind ℓ Pt (clsPredOne 0) isScanned)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = kPt) (hkPt : kPt ≤ 512)
    (CE : CoinTopEnv Prim bPrim S₀ bS₀)
    {ansG_in : G_in.Domain → ℕ} {n_in : ℕ} {qPredIn : G_in.Domain → Prop}
    {Ctx In : Type} {r_A w slotWords : ℕ}
    {initP0 : Ctx → (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (hNE_cap : ShortAnsNonemptyAt S₀ bS₀)
    (hNE_head : ShortAnsNonemptyAt S₀ bS₀_head)
    (prol : TopPrologue S₀ bS₀ .one clsPredOne (BitVec 256 × BitVec 256) Ctx
      512 r_A w slotWords (j.val + 1) initP0 true)
    (skel : SubSkel r_A)
    (sub : ∀ o : Ctx,
      AdvSubWhere (G := G_in) CE.AE ansG_in n_in qPredIn Unit r_A w slotWords (initP0 o) j.val)
    (hProlCaller : prol.callerBase = skel.numCallers)
    (hSkelMatch : ∀ o : Ctx, SubMatchesSkel skel (sub o))
    (hSubAIn0 : ∀ o : Ctx, (sub o).aInLen = 0)
    (hSubTime : ∀ o : Ctx, (sub o).timeBudget ≤ prol.subTime o)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 256)
    (ws : TransducerWireSpec G_in Prim T In Unit Bool Bool)
    (toIn : Ctx → (BitVec 256 × BitVec 256) → In)
    (inMode : StageInMode)
    (qFuel : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    {Inv : Ctx → ℕ → RAMSnapshot R.r → Prop}
    (S : Coin1Spec (qPredIn := qPredIn) (r_A := r_A) (initP0 := initP0) CE ansG_in n_in j G_geom R
      hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin Inv)
    (q_prim : ℕ) (hFitQPrim : Fits w q_prim)
    (hCallersFit : skel.numCallers + prol.numCallers + 3 < 2 ^ 64)
    (hrA : r_A + 4096 < immCapC)
    (hEllFit : 26 * ℓ + 20000 < 2 ^ w)
    (hProgLenSmall : 1100 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC)
    (hAbortFit : ∀ o < 15 * bankSz w,
      Fits w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8) ∧
      Fits w (o + wordsFor w (3 * qLenMax + 9 * ℓ + 2 ^ 23 + 8)))
    (hQBPrim : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel))
        (fun q => liftPred (clsPredOne 0) q = true) q_prim)
    (hGuardB : ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
      CompGuardBudget (clsPredOne 0) isScanned qLenMax w
        (simulateQ (restrictAnsAt (spec := S₀) bS₀)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)) B₀) :
    let cBase := skel.numCallers + prol.numCallers
    let cInit := coinPhaseCost w (cBase + 2) R.tInit Q_init
    let cStep := coinPhaseCost w (cBase + 2) R.tStep Q_step
    let cFin := coinPhaseCost w (cBase + 2) R.tFin Q_fin
    let T_linked := 8 + prol.totalBudget +
      (1 + stageInStepBound w inMode + cInit +
        qFuel * (21 * n_in + cStep + 20) + cFin + 35) + B₀ + abortOnceCost w ℓ qLenMax
    let D_linked := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      relocTransducer1BitsCoinTight R +
      500 * stageInCodeLen w inMode + 500 * (527 + 2 * cBase) + 500 + 1050000
    ∃ g' : (BitVec 256 × BitVec 256) → OracleComp (unifSpec + S₀) Bool,
      (∀ rc, IsQueryBoundP (g' rc) (fun q => q.isRight = true) q_prim) ∧
      TargetRAMWithin S₀ w sessionWireMin bS₀_head T_linked q_prim D_linked g' ∧
      ∀ rc : BitVec 256 × BitVec 256, (BitCodec.encode rc).length ≤ sessionWireMin →
        eqOnAnsAt (spec := S₀) bS₀ (g' rc)
          (prol.comp rc >>= fun o =>
            ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel) := by
  intro cBase cInit cStep cFin T_linked D_linked
  have hw1 : 1 ≤ w := by have := G_geom.hw_lo; omega
  have hProgLen540 : 540 + 2 * (skel.numCallers + prol.numCallers + 3) +
      prol.codeLen + skel.codeLen + stageInCodeLen w inMode +
      stageUnitLen r_A j hr₀ R.initP + stageUnitLen r_A j hr₀ R.handleP +
      stageUnitLen r_A j hr₀ R.finishP < immCapC := by
    clear * - hProgLenSmall; omega
  obtain ⟨_, _, hMain₀⟩ :=
    closeCoin1_prog_at15 CE j G_geom hNE_cap prol skel sub hProlCaller hSkelMatch hSubAIn0 hSubTime
      R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin S q_prim hFitQPrim hCallersFit
      hProgLen540 hQBPrim
  have hBits₀ :=
    closeCoin1Prog_bits_tight CE j G_geom prol skel R hr₀ ws toIn inMode qFuel Q_init Q_step Q_fin
      S q_prim hCallersFit hProgLen540
  let hubTailLen := 448 + 2 * (cBase + 3)
  let prolPC := 14 + hubTailLen
  let entryPC := prolPC + prol.codeLen
  let initUnitPC := entryPC + 1 + stageInCodeLen w inMode
  obtain ⟨uInit, huInit⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.initP := ⟨_, rfl⟩
  let subBasePC := initUnitPC + uInit
  let handleEntryPC := subBasePC + skel.codeLen
  let handleUnitPC := handleEntryPC + 30
  obtain ⟨uHandle, huHandle⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.handleP := ⟨_, rfl⟩
  let childHaltPC := handleUnitPC + uHandle
  let fuelZeroPC := childHaltPC + 6
  let loadFinPC := childHaltPC + 7
  let finUnitPC := loadFinPC + 4
  obtain ⟨uFin, huFin⟩ : ∃ u, u = stageUnitLen r_A j hr₀ R.finishP := ⟨_, rfl⟩
  let initCallPC := finUnitPC + uFin
  let handleCallPC := initCallPC + 2
  let finCallPC := handleCallPC + 2
  let topHDonePC := finCallPC + 2
  obtain ⟨abortPC, habortPC⟩ : ∃ ab, ab = topHDonePC + 8 := ⟨_, rfl⟩
  obtain ⟨retTargets, hretTargets⟩ : ∃ rt, rt = skel.mkRetTargets subBasePC ++ prol.mkRetTargets prolPC ++
    [ relocCallDispPC initUnitPC R.initP,
      relocCallDispPC handleUnitPC R.handleP,
      relocCallDispPC finUnitPC R.finishP ] := ⟨_, rfl⟩
  obtain ⟨postPrefix, hPostPrefix⟩ : ∃ pp, pp =
    primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 14 retTargets abortPC ++
    prol.mkCode prolPC entryPC 14 abortPC ++
    ([ .const (sFuel1 j) qFuel ] ++
      stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP ++
    skel.mkCode subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC ++
    ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC,
       .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
      loadGQAtStageBankCode w j (handleEntryPC + 2)) ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP ++
    (extractBoolBitCode (sBit j) childHaltPC ++
      [ .jump loadFinPC,
        .const (sBit j) 0 ]) ++
    loadBoolForStageCode w j ++
    relocCallUnit (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP ++
    (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
     coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) ++
    canonBoolHaltCode w slotWords topHDonePC := ⟨_, rfl⟩
  have hpEq : closeCoin1Prog CE j prol skel R hr₀ inMode qFuel q_prim =
      constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
      queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
      (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix, hretTargets, habortPC]
    dsimp only [closeCoin1Prog, closeCoin1ProgBody, cBase, hubTailLen, prolPC, entryPC, initUnitPC,
      subBasePC, handleEntryPC, handleUnitPC, childHaltPC, fuelZeroPC, loadFinPC, finUnitPC,
      initCallPC, handleCallPC, finCallPC, topHDonePC]
    rw [← huInit, ← huHandle, ← huFin]
    simp only [List.append_assoc]
  have hAbortEq : 8 + queryDispatchLen .one + postPrefix.length = abortPC := by
    have hRetLen : retTargets.length = cBase + 3 := by
      rw [hretTargets]; dsimp only [cBase]
      simp only [List.length_append, skel.hRetLen, prol.hRetLen, List.length_cons, List.length_nil]
    rw [hPostPrefix, habortPC]
    dsimp only [queryDispatchLen]
    simp only [List.length_append, primHubTailCode_length, hRetLen, prol.hCodeLen,
      stageInCode_length, relocCallUnit_stage_length, skel.hCodeLen, loadGQAtStageBankCode_length,
      extractBoolBitCode_length, loadBoolForStageCode_length, coinQCallCode_length,
      canonBoolHaltCode_length, List.length_cons, List.length_nil]
    rw [← huInit, ← huHandle, ← huFin]
    clear * -
    dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC,
      loadFinPC, childHaltPC, handleUnitPC, handleEntryPC, subBasePC, initUnitPC,
      entryPC, prolPC, hubTailLen]
    omega
  have hGeProl : 14 ≤ prolPC := Nat.le_add_right 14 hubTailLen
  have hGeEnt : 14 ≤ entryPC := le_trans hGeProl (Nat.le_add_right _ _)
  have hGeIU : 14 ≤ initUnitPC := le_trans hGeEnt (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hGeSub : 14 ≤ subBasePC := le_trans hGeIU (Nat.le_add_right _ _)
  have hGeHE : 14 ≤ handleEntryPC := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeHU : 14 ≤ handleUnitPC := le_trans hGeHE (Nat.le_add_right _ _)
  have hGeCH : 14 ≤ childHaltPC := le_trans hGeHU (Nat.le_add_right _ _)
  have hGeFZ : 14 ≤ fuelZeroPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeLF : 14 ≤ loadFinPC := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeFU : 14 ≤ finUnitPC := le_trans hGeLF (Nat.le_add_right _ _)
  have hGeIC : 14 ≤ initCallPC := le_trans hGeFU (Nat.le_add_right _ _)
  have hGeHC : 14 ≤ handleCallPC := le_trans hGeIC (Nat.le_add_right _ _)
  have hGeFC : 14 ≤ finCallPC := le_trans hGeHC (Nat.le_add_right _ _)
  have hGeHD : 14 ≤ topHDonePC := le_trans hGeFC (Nat.le_add_right _ _)
  have hGeAb : 14 ≤ abortPC := habortPC ▸ le_trans hGeHD (Nat.le_add_right _ _)
  have hGeSubEnt : 14 ≤ subBasePC + skel.entryOff := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeSubQR : 14 ≤ subBasePC + skel.qRetOff := le_trans hGeSub (Nat.le_add_right _ _)
  have hGeMid : 14 ≤ CE.AE.PE.midPrimHubPC 14 := (CE.AE.PE.hMidHubOff 14).1
  have hGeRaw : 14 ≤ CE.rawPrimHubPC 14 := (CE.hRawHubOff 14).1
  have hGeCH5 : 14 ≤ childHaltPC + 5 := le_trans hGeCH (Nat.le_add_right _ _)
  have hGeHD5 : 14 ≤ topHDonePC + 5 := le_trans hGeHD (Nat.le_add_right _ _)
  let tgtOK := ValidCapTarget 6 (queryDispatchLen .one) [6 + (bootPreBody (r_A := r_A) w prolPC).length]
  have hTgtGe14 : ∀ t, 14 ≤ t → tgtOK t := fun t ht =>
    ⟨by clear * - ht; omega,
     fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; dsimp [queryDispatchLen]; clear * - ht hs; omega⟩
  have hTgt8 : tgtOK 8 :=
    ⟨by clear * -; omega,
     fun s hs => by simp only [bootPreBody_length, List.mem_singleton] at hs; clear * - hs; omega⟩
  have bDisp0 := relocCallDispPC_bounds (r_A := r_A) j hr₀ initUnitPC R.initP
  have bDisp1 := relocCallDispPC_bounds (r_A := r_A) j hr₀ handleUnitPC R.handleP
  have bDisp2 := relocCallDispPC_bounds (r_A := r_A) j hr₀ finUnitPC R.finishP
  have hPreAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (bootPreBody w prolPC) :=
    bootPreBody_progAllowed w prolPC hGeProl
  have hPostAllow : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg)
      tgtOK (postPrefix ++ abortHaltCode w slotWords) := by
    rw [hPostPrefix]
    have pF1 : isProtectedCapReg (sFuel1 (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have pBit : isProtectedCapReg (sBit (r_A := r_A) j) = false := not_isProtectedCapReg_fR _
    have rBit : (!isProtectedCapReg (sBit (r_A := r_A) j)) = true := by rw [pBit]; rfl
    have a0 := primHubTailCode_progAllowed (r_A := r_A) hrChain (hubBuf1Addr w) (hubBuf2Addr w)
      8 14 retTargets abortPC hTgt8 (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t ht)
      (fun t ht => by
        rw [hretTargets] at ht
        rcases List.mem_append.1 ht with ht12 | ht3
        · rcases List.mem_append.1 ht12 with ht1 | ht2
          · exact hTgtGe14 t (le_trans hGeSub (skel.hRetBounds subBasePC t ht1).1)
          · exact hTgtGe14 t (le_trans hGeProl (prol.hRetBounds prolPC t ht2).1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht3
          rcases ht3 with rfl | rfl | rfl
          · exact hTgtGe14 _ (le_trans hGeIU bDisp0.1)
          · exact hTgtGe14 _ (le_trans hGeHU bDisp1.1)
          · exact hTgtGe14 _ (le_trans hGeFU bDisp2.1))
    have a1 := prol.hProgAllowed prolPC entryPC 14 abortPC
      (hTgtGe14 _ hGeEnt) (fun _ _ => hTgtGe14 _ (Nat.le_add_right 14 _))
      (hTgtGe14 _ hGeAb) (fun t ht _ => hTgtGe14 t (le_trans hGeProl ht))
    have a2 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .const (sFuel1 j) qFuel ] ++
          stageInCode w slotWords j.val (stageBank w j) (entryPC + 1) inMode) :=
      progAllowed_append (by simp [ProgAllowed, InstrAllowed, pF1])
        (stageInCode_progAllowed w slotWords j.val (stageBank w j) (entryPC + 1) inMode
          (fun t ht _ => hTgtGe14 t (le_trans hGeEnt (le_trans (Nat.le_succ _) ht))))
    have a3 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      initUnitPC initCallPC (subBasePC + skel.entryOff) abortPC R.initP
      (hTgtGe14 _ hGeIC) (hTgtGe14 _ hGeSubEnt) (hTgtGe14 _ hGeAb)
      (fun t ht => hTgtGe14 t (le_trans hGeIU ht))
    have a4 := skel.hProgAllowed subBasePC handleEntryPC childHaltPC (CE.AE.PE.midPrimHubPC 14) abortPC
      (hTgtGe14 _ hGeHE) (hTgtGe14 _ hGeCH) (hTgtGe14 _ hGeMid) (hTgtGe14 _ hGeAb)
      (fun t ht => hTgtGe14 t (le_trans hGeSub ht))
      (fun t ht => hTgtGe14 t (le_trans (by decide : 14 ≤ 21) ht))
    have a5 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        ([ .branch (.eq (sFuel1 j) regZero) fuelZeroPC,
           .bin .sub (sFuel1 j) (sFuel1 j) regOne ] ++
          loadGQAtStageBankCode w j (handleEntryPC + 2)) :=
      progAllowed_append
        (by have hFZ := hTgtGe14 fuelZeroPC hGeFZ; simp [ProgAllowed, InstrAllowed, pF1, hFZ])
        (loadGQAtStageBankCode_progAllowed w j (handleEntryPC + 2)
          (fun t ht _ => hTgtGe14 t (le_trans hGeHE (le_trans (Nat.le_add_right _ 2) ht))))
    have a6 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      handleUnitPC handleCallPC (subBasePC + skel.qRetOff) abortPC R.handleP
      (hTgtGe14 _ hGeHC) (hTgtGe14 _ hGeSubQR) (hTgtGe14 _ hGeAb)
      (fun t ht => hTgtGe14 t (le_trans hGeHU ht))
    have a7 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (extractBoolBitCode (sBit j) childHaltPC ++ [ .jump loadFinPC, .const (sBit j) 0 ]) :=
      progAllowed_append
        (extractBoolBitCode_progAllowed (sBit j) childHaltPC rBit (hTgtGe14 _ hGeCH5))
        (by have hLF := hTgtGe14 loadFinPC hGeLF; simp [ProgAllowed, InstrAllowed, pBit, hLF])
    have a8 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (loadBoolForStageCode w j) := loadBoolForStageCode_progAllowed w j
    have a9 := relocCallUnit_progAllowed (r_A := r_A) (embStage j hr₀) (stageBank w j) (bankSz w)
      finUnitPC finCallPC topHDonePC abortPC R.finishP
      (hTgtGe14 _ hGeFC) (hTgtGe14 _ hGeHD) (hTgtGe14 _ hGeAb)
      (fun t ht => hTgtGe14 t (le_trans hGeFU ht))
    have a10 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (coinQCallCode (cBase + 0) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 1) (CE.rawPrimHubPC 14) ++
         coinQCallCode (cBase + 2) (CE.rawPrimHubPC 14)) :=
      progAllowed_append
        (progAllowed_append
          (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw))
          (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw)))
        (coinQCallCode_progAllowed _ _ (hTgtGe14 _ hGeRaw))
    have a11 := canonBoolHaltCode_progAllowed (r_A := r_A) w slotWords topHDonePC (hTgtGe14 _ hGeHD5)
    have a12 : ProgAllowed (fun rg : Fin (linkRegs rChain r_A) => !isProtectedCapReg rg) tgtOK
        (abortHaltCode w slotWords) := abortHaltCode_progAllowed w slotWords
    exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
        a0 a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) a11) a12
  rw [hpEq] at hBits₀ hMain₀
  have hUpg := guardSingleHubProg_upgrade S₀ (In := BitVec 256 × BitVec 256) (n_in := sessionWireMin)
    (cap0 := q_prim) (cap1 := 0) (abortPC := abortPC)
    (T₀ := 8 + prol.totalBudget + (1 + stageInStepBound w inMode + cInit +
      qFuel * (21 * n_in + cStep + 20) + cFin + 35))
    (T' := T_linked) (Q₀ := q_prim)
    (D₀ := natFieldBits r_A + prol.instrBitsBound + skel.instrBitsBound +
      relocTransducer1BitsCoinTight R +
      500 * stageInCodeLen w inMode + 500 * (527 + 2 * cBase) + 500)
    (D' := D_linked) (B₀ := B₀)
    (preBody := bootPreBody w prolPC) (postPrefix := postPrefix)
    kind .one G_geom hSpec hPtEq hkPt hNE_cap hNE_head (Or.inl rfl)
    (modeSpec_one S₀ hw1) (bootPreBody_length w prolPC) hAbortEq hPreAllow hPostAllow
    hrA hEllFit
    (by
      rw [← huInit, ← huHandle, ← huFin] at hProgLenSmall
      rw [habortPC]
      dsimp only [topHDonePC, finCallPC, handleCallPC, initCallPC, finUnitPC,
        loadFinPC, childHaltPC, handleUnitPC, handleEntryPC, subBasePC,
        initUnitPC, entryPC, prolPC, hubTailLen, cBase]
      generalize immCapC = C at hProgLenSmall ⊢
      clear * - hProgLenSmall
      omega)
    hAbortFit
    (fun rc => prol.comp rc >>= fun o =>
      ambCoinEval1 CE.liftCoin R w RAMMacros.none ws (sub o).comp (toIn o rc) qFuel)
    hBits₀ le_rfl le_rfl
    (fun rc hrc => ⟨(hMain₀ rc).1, (hMain₀ rc).2, hGuardB rc hrc⟩)
  have hQBAll : ∀ rc : BitVec 256 × BitVec 256,
      IsQueryBoundP
        (evalOracleRAM (spec := S₀) w RAMMacros.none
          (guardSingleHubProg kind .one w ℓ kPt abortPC
            (constBootHeader w q_prim 0 0 0 ++ bootPreBody w prolPC ++
              queryDispatchCode w (2 ^ w - 1) .one regALen regOutLen abortPC 8 ++
              (postPrefix ++ abortHaltCode w slotWords)))
          false T_linked rc)
        (fun q => q.isRight = true) q_prim := fun rc =>
    guardSingleHub_isQueryBoundP_one S₀ (cap0 := q_prim) (abortPC := abortPC) (T := T_linked)
      (ℓ := ℓ) (kPt := kPt) (preBody := bootPreBody w prolPC)
      (postBody := postPrefix ++ abortHaltCode w slotWords)
      kind hw1 (bootPreBody_length w prolPC) hGeAb hPreAllow hPostAllow false rc
  exact ⟨_, hQBAll, hUpg.1, hUpg.2⟩

end Computational.Proofs.WordRAM.Session.TightAdviceCoinTight
