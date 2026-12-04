/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsLiftCost  -- proof-setup: allow-public-import statements use FsAdv1Code/FsAdv2Code/FsAdv1OK/FsAdv2OK/FsAdv1Sim/FsAdv2Sim/fsCostedRedsInst
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import statements use reSampI/reSampR/reSampR2/DEqS
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import statements use atomicBaseRand/unifSampR
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.MacroLift

/-!
# Re-sampled (`reSampR`) Session FS compilation & `DEqS` / `=ᵈ` map agreement (`FsReSamp`)

Untrusted, proofs only. Switches the Session FS compilation and adversary-map agreement layer from
syntactic equality (`=`, unsatisfiable at `w = 64` for 128/256/512-bit uniform draws under
`RAMMacros.none`) to `ReSamp` + `ReSampDist.DEqS` / `=ᵈ` over `UnifSampRandAtomic.atomicBaseRand`:

1. **Generic `OpQuery` × `ReSamp` cost & query commutations** (`Section 1`):
   * `(liftRed (reSampI I f) E tbl (noStbl _) (reSampR f R)).totalCost q =
      (liftRed I E tbl (noStbl I) R).totalCost q` (and two-stage `liftRed2_reSampR2_totalCost`).
   * `(liftC (reSampI I f) E tbl (noStbl _) (reSampC f c)).queries w (fun _ => 0) =
      (liftC I E tbl (noStbl I) c).queries w (fun _ => 0)`.
   * Two-stage `evalTwoStage1_reSampR2` (`DEqS`) and `evalTwoStage1_reSampR2_coin` (`=ᵈ`).
2. **Word-by-word re-sampled FS target interfaces & compilation** (`Section 2`):
   * `fsSampFn ℓ Pt w hw`: word-by-word sampler `unifSampR AtomicBaseUnif.cost (atomicBaseRand …)`.
   * `fsaeadPubTargetIfaceR`, `slotOtccaTargetIfaceR`, `saltPrfTargetIfaceR`,
     `wireOtccaTargetIfaceR`, `coinOnlyBaseIfaceR` — each padded interface's `.smp` is
     definitionally (`rfl`) `unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw)`, so
     `UnifSampRandAtomic.atomicSampCodeR w hw rfl` supplies macro-free `SampCode` at `w ≥ 64`.
   * `FsCompileCodeR` and `compileFsRAMRedsR` compiling `reSampFsCostedReds`.
3. **`FsRAMRedsOK` with `hcost` unconditionally discharged** (`Section 3`):
   * `FsCoin2OKR`, `FsCompileOKR` → `fsRAMRedsOK_compileR`, and `FsInstOKR` → `fsRAMRedsOK_instR` /
     `fsRAMRedsOK_instR_session` (all 9 `hcost` fields discharged via `FsLiftCost`).
4. **`DEqS` / `=ᵈ` `FsMapsAgreeDEq` with `hY` unconditionally discharged** (`Section 4`):
   * `FsMapsAgreeDEq` — field-by-field `DEqS (fun n => query (.inl n))` on the 7 oracle-target maps
     and `∀ rc, … =ᵈ …` on the 2 PRG maps, **definitionally (`rfl`) identical** to SC4's
     `MapsCongr.FsAgree`.
   * `FsCompileSimR` → `fsToMaps_agreeR`, and `FsInstSimR` → `fsToMaps_agree_instR` /
     `fsToMaps_agree_instR_session` (all 9 `hY` output query-cap fields discharged via
     `FsQueryCaps`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsReSamp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMSnapshot GameWireCodec
  RAMHandleChainHaltsWithin RAMStage1ChainHaltsWithin TwoStageRAMTransducer)
open _root_.MainSecurity.RAMBound (ramTime ramBudget2)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction AtomicBaseUnif atomicBaseSamplers atomicSig atomicFsOps BV256
  coinOnlyBaseIface saltPrfTargetIface wireOtccaTargetIface slotOtccaTargetIface
  fsaeadPubTargetIface fsaeadRatchetCodec)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv fsSlotCount FsCostedReds evalTwoStage1)
open _root_.CryptoVerification.E2E (FsPubAdv SlotAdv FsMaps ratchetFsAdapterBudgetN
  fsRatchetCostBudgetN)
open _root_.CryptoVerification.E2E.RAM (SessPrimArgs FsG FsPubG SlotG SaltPrfG WireG FsRAMReds
  FsRAMRedsOK gameOf fsQ advWire advWire2 advDflt coinWire2 coinCls coinDflt CoinRed2OK runAdv
  runAdv2 runCoin2 lawful_saltPrfG_domain lawful_saltPrfG_sigma lawful_wireG_domain
  lawful_wireG_sigma lawful_fsPubG_domain lawful_fsPubG_sigma lawful_slotG_domain
  lawful_slotG_sigma)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl withOpQ guardQ liftE liftC liftRed
  liftRed2 WireBij inlRed2_totalCost inlRed2_eval1 inlRed2_eval2)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padCoinIface coinEmb padRestC coinWireBij)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed dummyTwoStageRed)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedHolesRB AllGameQueries phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B RedHoles2NYB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2
  totalCost_reSampR totalQueries_reSampR totalCost_reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR eval1_reSampR2
  eval2_reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessPrimDomain
  canon_sessPrimSigma lawful_primAdd_domain canon_primAdd_sigma)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (runCoin2_coinCompile2B
 ansOK_fsTbl_simCoin)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij slotOtccaWireBij
  fsaeadPubWireBij wireOtccaSurj saltPrfTargetIface_fwdU slotOtccaTargetIface_fwdU
  fsaeadPubTargetIface_fwdU wireOtccaTargetIface_fwdU coinOnlyBaseIface_fwdU)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv fsTblCoin fsCovCoin fsPadIface
  fsPadSurj fsLiftRest1 fsLiftRest2 FsAdv1Code FsAdv2Code FsAdv1OK FsAdv2OK FsAdv1Sim FsAdv2Sim
  fsDslMaps)
open Computational.Proofs.WordRAM.Session.FsLiftCost (FsInstAdv1OK FsInstAdv2OK pubRed_hcost
 lSaltRed_hcost lWireRed_hcost)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (liftRed_advCls_queryBound
  liftRed2_advCls_queryBound liftRed2_coinCls_queryBound fsTblAdv_one_le_cost fsTblCoin_one_le_cost
  fsTblAdv_advCls0_false)

/-! ## 1. Generic `OpQuery` × `ReSamp` cost, query, and two-stage `DEqS` / `=ᵈ` transfers -/

section GenericReSampLift

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T')

theorem liftE_reSampI_cost {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e).cost =
      (liftE I E tbl (noStbl I) e).cost := by
  induction e with
  | op o a iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, Comp.cost, iha]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, guardQ]
      split_ifs <;> simp only [Comp.cost, iha]
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [Comp.cost, Comp.wk1, Comp.wk2, Comp.renameM_cost, *]

private theorem ite_eq_of2 {α₁ α₂ β : Type} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    (hc : c₁ ↔ c₂) (g₁ : α₁ → β) (g₂ : α₂ → β) {a₁ b₁ : α₁} {a₂ b₂ : α₂}
    (ha : g₁ a₁ = g₂ a₂) (hb : g₁ b₁ = g₂ b₂) :
    g₁ (if c₁ then a₁ else b₁) = g₂ (if c₂ then a₂ else b₂) := by
  by_cases h₁ : c₁
  · have h₂ := hc.mp h₁
    simp only [h₁, h₂, ↓reduceIte, ha]
  · have h₂ := mt hc.mpr h₁
    simp only [h₁, h₂, ↓reduceIte, hb]

theorem liftC_reSampC_cost {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f c)).cost =
      (liftC I E tbl (noStbl I) c).cost := by
  induction c with
  | ret e => exact liftE_reSampI_cost f E tbl e
  | sample s e =>
    simp only [reSampC, liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
    refine ite_eq_of2 Iff.rfl Comp.cost Comp.cost rfl ?_
    show (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e).cost + (1 + I.smp.sCost s) + 1 =
      (liftE I E tbl (noStbl I) e).cost + (1 + I.smp.sCost s) + 1
    rw [liftE_reSampI_cost]
  | query g e =>
    dsimp only [reSampC, liftC]
    refine ite_eq_of2 Iff.rfl Comp.cost Comp.cost rfl ?_
    show (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e).cost + (1 + I.qCost g) + 1 =
      (liftE I E tbl (noStbl I) e).cost + (1 + I.qCost g) + 1
    rw [liftE_reSampI_cost]
  | _ =>
    simp only [reSampC, liftC]
    try split_ifs
    all_goals
      simp only [Comp.cost, Comp.wk1, Comp.renameM_cost, liftE_reSampI_cost, *]

theorem liftRed_reSampR_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampR f R)).totalCost q =
      (liftRed I E tbl (noStbl I) R).totalCost q := by
  have h1 := liftC_reSampC_cost f E tbl R.init
  have h2 := liftC_reSampC_cost f E tbl R.handle
  have h3 := liftC_reSampC_cost f E tbl R.finish
  dsimp only [CostedReduction.totalCost, reSampR, liftRed]
  rw [h1, h2, h3]
  rfl

theorem liftRed2_reSampR2_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampR2 f R)).totalCost q =
      (liftRed2 I E tbl (noStbl I) R).totalCost q := by
  have h1 := liftC_reSampC_cost f E tbl R.init
  have h2 := liftC_reSampC_cost f E tbl R.handlePre
  have h3 := liftC_reSampC_cost f E tbl R.chDone
  have h4 := liftC_reSampC_cost f E tbl R.resume
  have h5 := liftC_reSampC_cost f E tbl R.handlePost
  have h6 := liftC_reSampC_cost f E tbl R.finish
  dsimp only [TwoStageCostedReduction.totalCost, reSampR2, liftRed2]
  rw [h1, h2, h3, h4, h5, h6]
  rfl

theorem evalTwoStage1_reSampR2 (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut .unit .unit out)
    (fuel : ℕ) (dflt : aOut.denote)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    DEqS (fun n => I.fwdU n)
      (evalTwoStage1 (reSampR2 f R) fuel dflt A x)
      (evalTwoStage1 R fuel dflt A x) :=
  (eval1_reSampR2 f hf R A x fuel dflt).bind fun o =>
    eval2_reSampR2 f hf R o.2 () fuel dflt

theorem evalTwoStage1_reSampR2_coin {I₀ : Iface S unifSpec} (f₀ : SampFn I₀)
    (hf : ∀ s x, f₀ s x =ᵈ I₀.smp.samp s x)
    (hIU : ∀ n, I₀.fwdU n = (liftM (unifSpec.query n) : OracleComp unifSpec (unifSpec.Range n)))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I₀ G Cd rIn aIn aOut .unit .unit out)
    (fuel : ℕ) (dflt : aOut.denote)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    evalTwoStage1 (reSampR2 f₀ R) fuel dflt A x =ᵈ evalTwoStage1 R fuel dflt A x := by
  have hdeq := evalTwoStage1_reSampR2 f₀ hf R fuel dflt A x
  have hc : ∀ n, simulateQ (QueryImpl.id' unifSpec) (I₀.fwdU n) =ᵈ $[0..n] := fun n => by
    rw [hIU n, simulateQ_id']
    exact EvalDistEq.refl _
  simpa only [simulateQ_id'] using hdeq.probComp (QueryImpl.id' unifSpec) hc

/-- Transfer `WireSurj W J` to `reSampI J f` (query tags, domains, codomains, `enc` and `dec` are
definitionally unchanged by `reSampI`). -/
@[expose] def wireSurjReSamp {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    {J : Iface S (unifSpec + W)} (B : WireSurj W J) (f : SampFn J) :
    WireSurj W (reSampI J f) where
  toQ := B.toQ
  enc_eq := B.enc_eq
  ofQ := B.ofQ
  toQ_ofQ := B.toQ_ofQ
  ansBack := B.ansBack
  dec_heq := B.dec_heq
  ansFwd := B.ansFwd
  back_fwd := B.back_fwd
  fwd_back := B.fwd_back

end GenericReSampLift

/-! ## 2. Word-by-word re-sampled FS target interfaces & compilation -/

section Defs

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

/-- Word-by-word uniform sampler function replacing `atomicBaseSamplers ℓ Pt`. -/
@[expose] def fsSampFn (w : ℕ) (hw : 0 < w) :
    (s : (atomicBaseSamplers ℓ Pt).Samp) → ((atomicBaseSamplers ℓ Pt).sDom s).denote →
      ProbComp ((atomicBaseSamplers ℓ Pt).sTy s).denote :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) s

/-- Re-sampled `fsaeadPubTargetIface`. -/
abbrev fsaeadPubTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

/-- Re-sampled `slotOtccaTargetIface`. -/
abbrev slotOtccaTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

/-- Re-sampled `saltPrfTargetIface`. -/
abbrev saltPrfTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

/-- Re-sampled `wireOtccaTargetIface`. -/
abbrev wireOtccaTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (wireOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

/-- Re-sampled `coinOnlyBaseIface`. -/
abbrev coinOnlyBaseIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw)

instance instIsEmptyCoinOnlyBaseIfaceRTag (w : ℕ) (hw : 0 < w) :
    IsEmpty (coinOnlyBaseIfaceR ℓ Pt w hw).Tag :=
  inferInstanceAs (IsEmpty Empty)

/-- Wire surjection for `fsaeadPubTargetIfaceR`. -/
@[expose] def fsaeadPubWireSurjR [Inhabited Pt] (w : ℕ) (hw : 0 < w) :
    WireSurj (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (fsaeadPubWireBij ℓ Pt).toSurj (fsSampFn ℓ Pt w hw)

/-- Wire surjection for `slotOtccaTargetIfaceR`. -/
@[expose] def slotOtccaWireSurjR [Inhabited Pt] (w : ℕ) (hw : 0 < w) :
    WireSurj (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (slotOtccaWireBij ℓ Pt).toSurj (fsSampFn ℓ Pt w hw)

/-- Wire surjection for `saltPrfTargetIfaceR`. -/
@[expose] def saltPrfWireSurjR (w : ℕ) (hw : 0 < w) :
    WireSurj SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (saltPrfWireBij ℓ Pt).toSurj (fsSampFn ℓ Pt w hw)

/-- Wire surjection for `wireOtccaTargetIfaceR`. -/
@[expose] def wireOtccaSurjR (w : ℕ) (hw : 0 < w) :
    WireSurj (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (wireOtccaSurj ℓ Pt) (fsSampFn ℓ Pt w hw)

variable (C : Crypto) (encT : Pt → PublicKey)

/-- Padded coin-target interface over `coinOnlyBaseIfaceR`. Note `(fsCoinPadIfaceR …).smp` is
definitionally `unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw)`. -/
abbrev fsCoinPadIfaceR (w : ℕ) (hw : 0 < w) :=
  padCoinIface ℓ Pt (fsCovCoin ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw)

/-- Wire bijection of `fsCoinPadIfaceR` onto `sessPrimSpec ℓ Pt`. -/
@[expose] def fsCoinBijR (w : ℕ) (hw : 0 < w) :
    WireBij (sessPrimSpec ℓ Pt) (fsCoinPadIfaceR ℓ Pt C encT w hw) :=
  coinWireBij ℓ Pt (fsCovCoin ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw)

/-- Padded two-stage lift over `coinOnlyBaseIfaceR`. -/
@[expose, reducible] def fsLiftCoin2R (w : ℕ) (hw : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      rIn aIn .bool .unit .unit .bool) :=
  liftRestRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
    (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) (padRestC ℓ Pt fsCov) R

/-- Compiler hole-code witness for a re-sampled two-stage FS coin-target reduction. -/
structure FsCoin2CodeR (w : ℕ) (hw : 0 < w) where
  B : Nat
  E : ExtCode (atomicFsOps ℓ Pt C encT)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw)
  rc : RedCode2

/-- Compile a re-sampled two-stage FS coin-target reduction with `cd` at word width `w`. -/
@[expose] def FsCoin2CodeR.compile {w : ℕ} {hw : 0 < w} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (cd : FsCoin2CodeR ℓ Pt C encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      rIn aIn .bool .unit .unit .bool) : TwoStageRAMTransducer :=
  compileRed2B cd.B w cd.E cd.EC (fsLiftCoin2R ℓ Pt C encT w hw R) cd.rc

/-- Compiler hole-code bundle for all nine re-sampled fields of `FsCostedReds` at word width `w`
(`0 < w`). Every `EC` field has `.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw)`
definitionally (`rfl`), so `UnifSampRandAtomic.atomicSampCodeR w hw rfl` instantiates `SampCode`
with zero macros! -/
structure FsCompileCodeR (w : ℕ) (hw : 0 < w) where
  pubRed : FsAdv1Code ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)
  prgRedZero : ℕ → FsCoin2CodeR ℓ Pt C encT w hw
  multiRed : Bool → FsAdv2Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
  slotSaltRed : ℕ → FsAdv1Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
  lSaltRed : FsAdv1Code ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)
  slotWireRed : ℕ → FsAdv1Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
  lWireRed : FsAdv1Code ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
  prgRedAuth : ℕ → FsCoin2CodeR ℓ Pt C encT w hw
  multiRedAuth : Bool → FsAdv2Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)

/-- **Compiled word-RAM FS transducer bundle** from a DSL `FsCostedReds` bundle re-sampled via
`fsSampFn ℓ Pt w hw`. -/
@[expose] def compileFsRAMRedsR {idOf : Party → IdentityKey} (w : ℕ) (hw : 0 < w)
    (cd : FsCompileCodeR ℓ Pt C encT w hw) (R : FsCostedReds C protoSignalCodec ℓ encT idOf) :
    FsRAMReds where
  pubRed := cd.pubRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) R.pubRed)
  prgRedZero m := (cd.prgRedZero m).compile ℓ Pt C encT (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedZero m))
  multiRed la := (cd.multiRed la).compile ℓ Pt C encT w (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRed la))
  slotSaltRed m := (cd.slotSaltRed m).compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) (R.slotSaltRed m))
  lSaltRed := cd.lSaltRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) R.lSaltRed)
  slotWireRed m := (cd.slotWireRed m).compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) (R.slotWireRed m))
  lWireRed := cd.lWireRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) R.lWireRed)
  prgRedAuth m := (cd.prgRedAuth m).compile ℓ Pt C encT (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedAuth m))
  multiRedAuth la :=
    (cd.multiRedAuth la).compile ℓ Pt C encT w (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRedAuth la))

end Defs

/-! ## 3. Resource bounds (`FsRAMRedsOK`) with `hcost` discharged -/

section Bounds

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] {C : Crypto} {encT : Pt → PublicKey}

/-- Per-field resource-bound obligations for a re-sampled two-stage FS coin-target reduction. -/
structure FsCoin2OKR {κ : Type} {G : OracleSpec κ} (g : GameWireCodec G)
    {Cd : GameCodec (atomicSig ℓ Pt) G} (w : ℕ) (hw : 0 < w) (n qF cc : ℕ)
    (cd : FsCoin2CodeR ℓ Pt C encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : cd.B ≤ 32768
  hD : (cd.compile ℓ Pt C encT R).descBits ≤ (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).desc
  hPre : (cd.compile ℓ Pt C encT R).tPre ≤ ramTime cc qF n
  hPost : (cd.compile ℓ Pt C encT R).tPost ≤ ramTime cc qF n
  hcost : (liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
    (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) R).totalCost qF ≤ cc
  hover : ∃ cW c0 : Nat, cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + phaseOverhead cd.rc.cd + phaseOverhead cd.rc.res +
      phaseOverhead cd.rc.fin + qF * max (phaseOverhead cd.rc.pre) (phaseOverhead cd.rc.post) ≤
        cW * ((qF + 1) * (n + 1)) + c0
  hCh : ∀ rc : BitVec 256 × BitVec 256,
    @RAMStage1ChainHaltsWithin _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fsCoinBijR ℓ Pt C encT w hw).domCodec (fsCoinBijR ℓ Pt C encT w hw).pairCodec
      (fsCoinBijR ℓ Pt C encT w hw).domCodec (fsCoinBijR ℓ Pt C encT w hw).pairCodec
      ((coinWire2 ℓ Pt g rc ()).withBridges
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt C encT w hw))
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt C encT w hw)))
      (cd.compile ℓ Pt C encT R) w RAMMacros.none qF qF n
      (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).space

/-- `FsCoin2OKR` with `hcost` omitted (discharged via `FsLiftCost`). -/
structure FsInstCoin2OKR {κ : Type} {G : OracleSpec κ} (g : GameWireCodec G)
    {Cd : GameCodec (atomicSig ℓ Pt) G} (w : ℕ) (hw : 0 < w) (n qF cc : ℕ)
    (cd : FsCoin2CodeR ℓ Pt C encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : cd.B ≤ 32768
  hD : (cd.compile ℓ Pt C encT R).descBits ≤ (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).desc
  hPre : (cd.compile ℓ Pt C encT R).tPre ≤ ramTime cc qF n
  hPost : (cd.compile ℓ Pt C encT R).tPost ≤ ramTime cc qF n
  hover : ∃ cW c0 : Nat, cW ≤ 1024 ∧ c0 ≤ 1024 ∧
    phaseOverhead cd.rc.init + phaseOverhead cd.rc.cd + phaseOverhead cd.rc.res +
      phaseOverhead cd.rc.fin + qF * max (phaseOverhead cd.rc.pre) (phaseOverhead cd.rc.post) ≤
        cW * ((qF + 1) * (n + 1)) + c0
  hCh : ∀ rc : BitVec 256 × BitVec 256,
    @RAMStage1ChainHaltsWithin _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fsCoinBijR ℓ Pt C encT w hw).domCodec (fsCoinBijR ℓ Pt C encT w hw).pairCodec
      (fsCoinBijR ℓ Pt C encT w hw).domCodec (fsCoinBijR ℓ Pt C encT w hw).pairCodec
      ((coinWire2 ℓ Pt g rc ()).withBridges
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt C encT w hw))
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt C encT w hw)))
      (cd.compile ℓ Pt C encT R) w RAMMacros.none qF qF n
      (ramBudget2 w n (ramTime cc qF n) (ramTime cc qF n)).space

/-- Resource-bound obligations for `compileFsRAMRedsR` on an arbitrary `FsCostedReds` bundle. -/
structure FsCompileOKR {idOf : Party → IdentityKey} (w : ℕ) (hw : 0 < w) (n qR qep : ℕ)
    (cd : FsCompileCodeR ℓ Pt C encT w hw)
    (R : FsCostedReds C protoSignalCodec ℓ encT idOf) : Prop where
  pubRed : FsAdv1OK (fsaeadPubWireSurjR ℓ Pt w hw)
    (gameOf (FsG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep) cd.pubRed
    (reSampR (fsSampFn ℓ Pt w hw) R.pubRed)
  prgRedZero : ∀ j < fsSlotCount qR,
    FsCoin2OKR (gameOf (FsPubG Pt ℓ)) w hw n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedZero (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsAdv2OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep) (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsAdv1OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw) (R.slotSaltRed (slotToHybridHopIndex qR j)))
  lSaltRed : FsAdv1OK (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep) cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw) R.lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsAdv1OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw) (R.slotWireRed (slotToHybridHopIndex qR j)))
  lWireRed : FsAdv1OK (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep) cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw) R.lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsCoin2OKR (gameOf (FsPubG Pt ℓ)) w hw n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedAuth (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsAdv2OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep) (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRedAuth la))

section InstOKR

variable [DecidableEq Pt]

/-- **Reduced `FsCompileOKR` bundle for `fsCostedRedsInst`**: all wire bijections/surjections,
challenger codec laws, AND all nine lifted `totalCost` (`hcost`) fields are discharged. -/
structure FsInstOKR (w : ℕ) (hw : 0 < w) (n qR qep : ℕ)
    (cd : FsCompileCodeR ℓ Pt C encT w hw) (idOf : Party → IdentityKey) : Prop where
  pubRed : FsInstAdv1OK (fsaeadPubWireSurjR ℓ Pt w hw)
    (gameOf (FsG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep) cd.pubRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).pubRed)
  prgRedZero : ∀ j < fsSlotCount qR,
    FsInstCoin2OKR (gameOf (FsPubG Pt ℓ)) w hw n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).prgRedZero
          (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsInstAdv2OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep) (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsInstAdv1OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).slotSaltRed
          (slotToHybridHopIndex qR j)))
  lSaltRed : FsInstAdv1OK (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep) cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsInstAdv1OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).slotWireRed
          (slotToHybridHopIndex qR j)))
  lWireRed : FsInstAdv1OK (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) w n qR (ratchetFsAdapterBudgetN qR qep) cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsInstCoin2OKR (gameOf (FsPubG Pt ℓ)) w hw n qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).prgRedAuth
          (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsInstAdv2OK (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) w n qR (fsRatchetCostBudgetN qR qep) (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).multiRedAuth la))

end InstOKR

end Bounds

/-! ## 4. `DEqS` / `=ᵈ` adversary-map agreement (`FsMapsAgreeDEq`) & `hY`-discharged `FsInstSimR` -/

section Sim

/-- Canonical coin forwarder on `unifSpec + W` (definitionally identical to `MapsCongr.advCoin`). -/
@[expose] def fsAdvCoin {ι : Type} (W : OracleSpec ι) :
    QueryImpl unifSpec (OracleComp (unifSpec + W)) :=
  fun n => query (spec := unifSpec + W) (.inl n)

/-- Distributional agreement of two `OracleComp (unifSpec + W)` adversaries under every `CoinUnif`
stateful implementation (`ReSampDist.DEqS`, definitionally identical to `MapsCongr.AdvEq`). -/
abbrev FsAdvEq {ι : Type} {W : OracleSpec ι} {α : Type}
    (a b : OracleComp (unifSpec + W) α) : Prop :=
  DEqS (fsAdvCoin W) a b

/-- Pointwise `=ᵈ` agreement of two PRG distinguishers (definitionally identical to
`MapsCongr.PrgEq`). -/
abbrev FsPrgEq {R : Type} (a b : _root_.PRGScheme.PRGAdversary R) : Prop :=
  ∀ rc : R, a rc =ᵈ b rc

/-- **Field-by-field `DEqS` / `=ᵈ` agreement of two `FsMaps` bundles** on adversary classes
`K_fs`, `K_pub`, `K_slot` at fuel `qR` (every field is definitionally `rfl`-equal to SC4's
`MapsCongr.FsAgree`). -/
structure FsMapsAgreeDEq {Pt : Type} {ℓ : ℕ}
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop)
    (qR : ℕ) (M M' : FsMaps Pt ℓ) : Prop where
  pubRed : ∀ X, K_fs X → FsAdvEq (M.pubRed X) (M'.pubRed X)
  prgRedZero : ∀ j < fsSlotCount qR, ∀ X, K_pub X →
    FsPrgEq (M.prgRedZero (slotToHybridHopIndex qR j) X)
      (M'.prgRedZero (slotToHybridHopIndex qR j) X)
  multiRed : ∀ la X, K_pub X → FsAdvEq (M.multiRed la X) (M'.multiRed la X)
  slotSaltRed : ∀ j < fsSlotCount qR, ∀ X, K_slot X →
    FsAdvEq (M.slotSaltRed (slotToHybridHopIndex qR j) X)
      (M'.slotSaltRed (slotToHybridHopIndex qR j) X)
  lSaltRed : ∀ X, K_slot X → FsAdvEq (M.lSaltRed X) (M'.lSaltRed X)
  slotWireRed : ∀ j < fsSlotCount qR, ∀ X, K_slot X →
    FsAdvEq (M.slotWireRed (slotToHybridHopIndex qR j) X)
      (M'.slotWireRed (slotToHybridHopIndex qR j) X)
  lWireRed : ∀ X, K_slot X → FsAdvEq (M.lWireRed X) (M'.lWireRed X)
  prgRedAuth : ∀ j < fsSlotCount qR, ∀ X, K_pub X →
    FsPrgEq (M.prgRedAuth (slotToHybridHopIndex qR j) X)
      (M'.prgRedAuth (slotToHybridHopIndex qR j) X)
  multiRedAuth : ∀ la X, K_pub X → FsAdvEq (M.multiRedAuth la X) (M'.multiRedAuth la X)

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- Per-field simulation obligations for a re-sampled two-stage FS coin-target reduction. -/
structure FsCoin2SimR (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w : ℕ) (hw : 0 < w) (qF cc : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : ∀ rc : BitVec 256 × BitVec 256,
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
      (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs →
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop)
      (InvP : RAMSnapshot numRegs → (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).π.denote →
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop)
      (Reach1 Reach2 : Nat → (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop)
      (ReachP : (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).π.denote →
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYB _ _ _ _ (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) _ G Cd (.prod BV256 BV256) .unit
      .bool .unit .unit .bool
      (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC (fsLiftCoin2R ℓ Pt P.C P.encT w hw R) cd.rc
      ((coinWire2 ℓ Pt g rc ()).withBridges
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF rc ∧
    (∀ g' x', A g' x'
      ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x'
        (coinDflt ℓ Pt ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')))) ∧
    (∀ g' x' u, u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')) →
      A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X ∧
      ∀ j, IsQueryBoundP
        (evalTwoStage1
          (liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
            (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) R)
          qF false (fun _ => X) rc)
        (fun i => coinCls ℓ Pt j i = true) (![cc] j))

private theorem eq_trans_evalDistEq {α : Type} {a b c : ProbComp α} (hab : a = b)
    (hbc : b =ᵈ c) : a =ᵈ c :=
  hab ▸ hbc

private theorem bind_eval1_eq_evalTwoStage1 {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut .unit .unit out)
    (fuel : ℕ) {d₁ d₂ : aOut.denote} (hd : d₁ = d₂)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (R.eval1 A x fuel d₁ >>= fun o => R.eval2 o.2 () fuel d₁) = evalTwoStage1 R fuel d₂ A x := by
  subst hd
  unfold evalTwoStage1
  exact bind_congr fun ⟨_, _⟩ => rfl

theorem FsCoin2SimR.runCoin2_deq {P : SessPrimArgs ℓ Pt} {κ : Type}
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w : ℕ} {hw : 0 < w} {qF cc : ℕ} {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hs : FsCoin2SimR P g K_in w hw qF cc cd (reSampR2 (fsSampFn ℓ Pt w hw) R))
    {X : OracleComp (unifSpec + G) Bool} (hX : K_in X) :
    FsPrgEq
      (fun rc => runCoin2 P g rc () w qF cc
        (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw) R)) (fun _ => X) rc)
      (fun rc => evalTwoStage1 R qF false (fun _ => X) rc) := by
  intro rc
  obtain ⟨hB, hwB, hrc⟩ := hs
  obtain ⟨enc, A, Q_in, YOK, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh, hd, himpl, hK⟩ :=
    hrc rc
  obtain ⟨hG, hY⟩ := hK X hX
  have hdflt : (coinWire2 ℓ Pt g rc ()).cAOut.defaultVal = false := rfl
  have hY' : ∀ j, IsQueryBoundP
      ((fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)).eval1 (fun _ => X) rc
          qF (coinWire2 ℓ Pt g rc ()).cAOut.defaultVal >>= fun o =>
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)).eval2 o.2 () qF
          (coinWire2 ℓ Pt g rc ()).cAOut.defaultVal)
      (fun i => coinCls ℓ Pt j i = true) (![cc] j) := fun j => by
    rw [hdflt]
    simpa only [evalTwoStage1, fsLiftCoin2R, liftRestRed2, inlRed2_eval1, inlRed2_eval2] using hY j
  have hrun := @runCoin2_coinCompile2B ℓ Pt _ _ _ _ _ _ (fsTblCoin ℓ Pt P.C P.encT)
    (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw) _ _ G Cd (.prod BV256 BV256) .unit
    _ _ cd.B w (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec
    (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec rfl rfl (coinOnlyBaseIface_fwdU ℓ Pt) enc A Q_in
    YOK cd.E cd.EC P g rc () cc (reSampR2 (fsSampFn ℓ Pt w hw) R) cd.rc Inv1 Inv2 InvP Reach1
    Reach2 ReachP rc qF hh hB hwB (fun _ => X) (fun _ => hG)
    (ansOK_fsTbl_simCoin P (coinOnlyBaseIfaceR ℓ Pt w hw)) hd himpl hy hY'
  exact eq_trans_evalDistEq
    (hrun.trans (bind_eval1_eq_evalTwoStage1
      (reSampR2 (I := coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw) R) qF hdflt (fun _ => X) rc))
    (evalTwoStage1_reSampR2_coin (fsSampFn ℓ Pt w hw) (atomicSampR_deq w hw)
      (coinOnlyBaseIface_fwdU ℓ Pt) R qF false (fun _ => X) rc)

/-- Simulation obligations for `compileFsRAMRedsR` on an arbitrary `FsCostedReds` bundle. -/
structure FsCompileSimR {idOf : Party → IdentityKey} (P : SessPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (qR qep : ℕ) (cd : FsCompileCodeR ℓ Pt P.C P.encT w hw)
    (R : FsCostedReds P.C protoSignalCodec ℓ P.encT idOf)
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop) :
    Prop where
  pubRed : FsAdv1Sim P (fsaeadPubWireSurjR ℓ Pt w hw)
    (gameOf (FsG Pt ℓ)) K_fs w qR qR (ratchetFsAdapterBudgetN qR qep) cd.pubRed
    (reSampR (fsSampFn ℓ Pt w hw) R.pubRed)
  prgRedZero : ∀ j < fsSlotCount qR,
    FsCoin2SimR P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedZero (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsAdv2Sim P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR qR (fsRatchetCostBudgetN qR qep) (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsAdv1Sim P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw) (R.slotSaltRed (slotToHybridHopIndex qR j)))
  lSaltRed : FsAdv1Sim P (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep) cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw) R.lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsAdv1Sim P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw) (R.slotWireRed (slotToHybridHopIndex qR j)))
  lWireRed : FsAdv1Sim P (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep) cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw) R.lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsCoin2SimR P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedAuth (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsAdv2Sim P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR qR (fsRatchetCostBudgetN qR qep) (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRedAuth la))

/-- `FsAdv1Sim` with `hY` omitted (discharged via `FsQueryCaps` + `ReSamp`). -/
structure FsInstAdv1SimR (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF : Nat) (cd : FsAdv1Code ℓ Pt P.C P.encT W I)
    (R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I))
      (Q_in : G.Domain → Prop)
      (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
      (Reach : Nat → R.σ.denote → Prop),
    @RedHolesRB _ _ _ _ (fsPadIface ℓ Pt P.C P.encT W I) _ G Cd .unit .unit
      .bool .bool (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in cd.E cd.EC (fsLiftRest1 ℓ Pt P.C P.encT W I R)
      cd.rc ((advWire ℓ Pt W g () ()).withBridge
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W I)))
      InvN Reach () qF ∧
    (∀ g' x', A g' x'
      ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W
          ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')))) ∧
    (∀ g' x' u, u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')) →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' u)) ∧
    (∀ X, K_in X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X)

/-- `FsAdv2Sim` with `hY` omitted (discharged via `FsQueryCaps` + `ReSamp`). -/
structure FsInstAdv2SimR (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF : Nat) (cd : FsAdv2Code ℓ Pt P.C P.encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit
      .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I))
      (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs →
        (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop)
      (InvP : RAMSnapshot numRegs → (fsLiftRest2 ℓ Pt P.C P.encT W I R).π.denote →
        (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop)
      (Reach1 Reach2 : Nat → (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop)
      (ReachP : (fsLiftRest2 ℓ Pt P.C P.encT W I R).π.denote →
        (fsLiftRest2 ℓ Pt P.C P.encT W I R).σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYB _ _ _ _ (fsPadIface ℓ Pt P.C P.encT W I) _ G Cd .unit .unit .bool
      .unit .unit .bool (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC (fsLiftRest2 ℓ Pt P.C P.encT W I R)
      cd.rc ((advWire2 ℓ Pt W g () ()).withBridges
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W I))
        (wireBridgeT (fsPadIface ℓ Pt P.C P.encT W I)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF () ∧
    (∀ g' x', A g' x'
      ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W
          ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')))) ∧
    (∀ g' x' u, u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')) →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' u)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X)

/-- `FsCoin2SimR` with `hY` omitted (discharged via `FsQueryCaps` + `ReSamp`). -/
structure FsInstCoin2SimR (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w : ℕ) (hw : 0 < w) (qF : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : ∀ rc : BitVec 256 × BitVec 256,
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
      (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs →
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop)
      (InvP : RAMSnapshot numRegs → (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).π.denote →
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop)
      (Reach1 Reach2 : Nat → (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop)
      (ReachP : (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).π.denote →
        (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYB _ _ _ _ (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw) _ G Cd (.prod BV256 BV256) .unit
      .bool .unit .unit .bool
      (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC (fsLiftCoin2R ℓ Pt P.C P.encT w hw R) cd.rc
      ((coinWire2 ℓ Pt g rc ()).withBridges
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw))
        (wireBridgeT (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF rc ∧
    (∀ g' x', A g' x'
      ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x'
        (coinDflt ℓ Pt ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')))) ∧
    (∀ g' x' u, u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')) →
      A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X)

/-- **Reduced `FsCompileSimR` bundle for `fsCostedRedsInst`**: wire surjections, `hIU`, `AnsOK`,
AND all nine output query-cap (`hY`) obligations are discharged! -/
structure FsInstSimR {idOf : Party → IdentityKey} (P : SessPrimArgs ℓ Pt)
    (w : ℕ) (hw : 0 < w) (qR : ℕ) (cd : FsCompileCodeR ℓ Pt P.C P.encT w hw)
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop) :
    Prop where
  pubRed : FsInstAdv1SimR P (fsaeadPubWireSurjR ℓ Pt w hw)
    (gameOf (FsG Pt ℓ)) K_fs w qR cd.pubRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).pubRed)
  prgRedZero : ∀ j < fsSlotCount qR,
    FsInstCoin2SimR P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero
          (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsInstAdv2SimR P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimR P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotSaltRed
          (slotToHybridHopIndex qR j)))
  lSaltRed : FsInstAdv1SimR P (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimR P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotWireRed
          (slotToHybridHopIndex qR j)))
  lWireRed : FsInstAdv1SimR P (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsInstCoin2SimR P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth
          (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsInstAdv2SimR P (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la))

private theorem reSampR2_guard_chDone_zero {Pr : Prop} [Decidable Pr]
    {S : Sig} {O : Ops S} {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} {f : SampFn I} {E : TEmbed T T'} {tbl : OpQTbl O T'}
    {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out)
    (wt : (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))).Tag → ℕ)
    (h1 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f R.chDone)).queries wt
      (fun _ => 0) = 0)
    (h2 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampC f (dummyTwoStageRed
        (I := I) (C := Cd) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
        dAIn dR dCh dOut).chDone)).queries wt (fun _ => 0) = 0) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampR2 f (guardTwoStageRed Pr R dAIn dR dCh dOut)).chDone).queries wt (fun _ => 0) = 0 := by
  by_cases hP : Pr
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = R by simp [guardTwoStageRed, hP]]; exact h1
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut =
      dummyTwoStageRed dAIn dR dCh dOut by simp [guardTwoStageRed, hP]]; exact h2

private theorem reSampR2_guard_handlePost_zero {Pr : Prop} [Decidable Pr]
    {S : Sig} {O : Ops S} {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} {f : SampFn I} {E : TEmbed T T'} {tbl : OpQTbl O T'}
    {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out)
    (wt : (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))).Tag → ℕ)
    (h1 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f R.handlePost)).queries wt
      (fun _ => 0) = 0)
    (h2 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampC f (dummyTwoStageRed
        (I := I) (C := Cd) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
        dAIn dR dCh dOut).handlePost)).queries wt (fun _ => 0) = 0) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampR2 f (guardTwoStageRed Pr R dAIn dR dCh dOut)).handlePost).queries wt
        (fun _ => 0) = 0 := by
  by_cases hP : Pr
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = R by simp [guardTwoStageRed, hP]]; exact h1
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut =
      dummyTwoStageRed dAIn dR dCh dOut by simp [guardTwoStageRed, hP]]; exact h2

private theorem reSampR_totalQueries_le {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} (I : Iface S T) (f : SampFn I) {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out) {q B : Nat}
    (h : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ B) :
    (reSampR f R).totalQueries (fun _ => 1) (fun _ => 0) q ≤ B :=
  (totalQueries_reSampR f R (fun _ => 1) (fun _ => 0) q).trans_le h

private theorem reSampR_totalCost_le {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} (I : Iface S T) (f : SampFn I) {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out) {q B : Nat}
    (h : R.totalCost q ≤ B) :
    (reSampR f R).totalCost q ≤ B :=
  (totalCost_reSampR f R q).trans_le h

private theorem reSampR2_totalQueries_le {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} (I : Iface S T) (f : SampFn I) {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {q B : Nat}
    (h : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ B) :
    (reSampR2 f R).totalQueries (fun _ => 1) (fun _ => 0) q ≤ B :=
  (totalQueries_reSampR2 f R (fun _ => 1) (fun _ => 0) q).trans_le h

private theorem reSampR2_totalCost_le {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} (I : Iface S T) (f : SampFn I) {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {q B : Nat} (h : R.totalCost q ≤ B) :
    (reSampR2 f R).totalCost q ≤ B :=
  (totalCost_reSampR2 f R q).trans_le h

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem prgRedZeroR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero m)).chDone).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem prgRedZeroR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero m)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem prgRedAuthR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth m)).chDone).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem prgRedAuthR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth m)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiRedR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la)).chDone).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiRedR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiRedAuthR_chDone_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la)).chDone).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiRedAuthR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]
  exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

end Sim

end Computational.Proofs.WordRAM.Session.FsReSamp
