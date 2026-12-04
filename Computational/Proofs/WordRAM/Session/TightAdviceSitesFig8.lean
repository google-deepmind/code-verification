/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red and dynFig8CompiledReds appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, and Red1RelocCap appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy, sessRelocBudget_tight33, red1QSites, and red1HSites appear in exported theorem signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceBudget
import Computational.Proofs.WordRAM.Session.TightAdviceFig8
import Computational.Proofs.WordRAM.Session.TightAdviceFig8BucketEngine
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros
import Computational.Proofs.WordRAM.Session.TightAdviceFig8MultiEngine
import Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine
import Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Site-Aware `2 ^ 33` (`1` GiB) Relocation Caps for All 10 `Fig8` Reductions (`TightAdviceSitesFig8`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Proves standalone `(red1QSites, red1HSites)` bounds and `Red1RelocCap relocTightPolicy` bounds at
`sessRelocBudget_tight33` (body slope `443` bits/instr, query-site weight `4929`, halt-site weight
`1409`) for all 10 `Fig8` reductions on `dynFig8CompiledReds`, matching `SessRedsRelocCapsAt` fields
5–14 verbatim:

| # | Field | `(qSites, hSites)` | `tight33` Cost (`b + 443*l + 4929*qS + 1409*hS + 243518`) | Tier Cap |
|---|---|---|---|---|
| 1 | `challSim` | `(86, 89)` | `162,812,813` | `XS`: `170,000,000` |
| 2 | `privRedB` | `(86, 89)` | `162,812,813` | `XS`: `170,000,000` |
| 3 | `redCKAAuth` | `(3205, 3208)` | `1,611,641,035` | `M1`: `1,620,000,000` |
| 4 | `redPRNGAuth` | `(3349, 3352)` | `1,612,553,707` | `M1`: `1,620,000,000` |
| 5 | `redFSAuth` | `(3010, 3013)` | `1,610,405,125` | `M1`: `1,620,000,000` |
| 6 | `redCKAPriv` | `(3706, 3709)` | `1,614,816,373` | `M1`: `1,620,000,000` |
| 7 | `redCKAPrivU` | `(3706, 3709)` | `1,614,816,373` | `M1`: `1,620,000,000` |
| 8 | `redPRNGPriv` | `(3506, 3509)` | `1,613,548,773` | `M1`: `1,620,000,000` |
| 9 | `redFSPriv` | `(3249, 3252)` | `1,611,919,907` | `M1`: `1,620,000,000` |
| 10 | `redFSPrivCoin` | `(3249, 3252)` | `1,611,919,907` | `M1`: `1,620,000,000` |
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (Header healEpoch)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_fig8)
open CryptoVerification.E2E.RAM (Fig8RAMReds sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow ramTime ramTimeK)
open ReductionDsl (Comp Expr Iface Ops Sig Ty bits ckaTargetIface fig8SmIface fsaeadHeaderIface
  prngTargetIface)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey elimDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedFSPriv dynFig8RedFSPrivCoin
  dynFig8RedPRNGAuth dynFig8RedPRNGPriv dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (compileFsMultiAtomicExt dynFig8RedFSAuth
  dynFig8RedFSAuthExt fig8RedFSAuthRawExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red dynFig8CompiledReds
  dynFig8XS)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8QC fsQC prngQC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap SessRelocBudget
  StageRelocPolicy)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8 (dynFig8ChallSim_tight36
  dynFig8PrivRedB_tight36 dynFig8RedCKAAuth_tight36 dynFig8RedCKAPrivU_tight36
  dynFig8RedCKAPriv_tight36 dynFig8RedFSAuth_tight36 dynFig8RedFSPrivCoin_tight36
  dynFig8RedFSPriv_tight36 dynFig8RedPRNGAuth_tight36 dynFig8RedPRNGPriv_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8BucketEngine (redCKAAuthBucketProg_cw_le
  redPRNGAuthBucketHybridProg_cw_le)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (qfCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks (redCKAPrivProg_cw_le
  redCKAPrivUProg_cw_le redFSPrivUniCoinProg_cw_le redFSPrivUniProg_cw_le redPRNGPrivProg_cw_le)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpW ckaSampL smSampL
  smQueryL)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8MultiEngine (
  redFSAuthMultiBucketProg_srcBounds)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine (challSimProg_tight
  privRedBProg_tight)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (red1HSites red1QSites
  red1RelocCap_relocTight_of_sites relocTightPolicy sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core (ckaOpQ ckaQCount_le_cWeight
  ckaQCount_noSampI_le_cWeight ckaSampQ compQCount compQCount_split_samp compSampCount
  compileDynFig8Red_sites_le fig8RedQCount_compileCkaAtomic_le fig8RedQCount_compileFsAtomic_le
  fig8RedQCount_compilePrngAtomic_le fig8RedQCount_compileSmAtomic_le
  fig8RedQCount_dummyFig8SmRed_eq fig8RedQCount_dynFig8SingleRed_le
  fig8RedQCount_elimDynRed_compileFsMultiAtomicExt_of_srcBounds
  fig8RedQCount_elimDynRed_liftStaticRed_dummyFig8SmRed_eq queryCountsOK_ckaSessQueryCode_opCap
  queryCountsOK_f8SessQueryCode_opCap queryCountsOK_fsSessQueryCode_opCap
  queryCountsOK_prngSessQueryCode_opCap smOpQ smQCount_le_qfCompLen)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8

/-- Record packaging the 10 `Fig8` site-aware relocation cap fields of
`SessRedsRelocCapsAt P B qep q` on `F : Fig8RAMReds`. -/
structure Fig8RedsRelocCapsAt (P : StageRelocPolicy) (B : SessRelocBudget P) (qep q : ℕ)
    (F : Fig8RAMReds) : Prop where
  challSim : Red1RelocCap P B.tierXS_B B.tierXS_I F.challSim
  privRedB : ∀ i < qep + 2, Red1RelocCap P B.tierXS_B B.tierXS_I (F.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redCKAAuth tL)
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redPRNGAuth tL t)
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q → Red1RelocCap P B.tierM1_B B.tierM1_I (F.redFSAuth stage la j tL t)
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redCKAPriv tL i)
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redCKAPrivU tL i)
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1RelocCap P B.tierM1_B B.tierM1_I (F.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, Red1RelocCap P B.tierM1_B B.tierM1_I (F.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, Red1RelocCap P B.tierM1_B B.tierM1_I (F.redFSPrivCoin i)

/-! ### §0. Arithmetic & Expression-Free `compSampCount ckaSampQ` Helpers -/

section SampHelpers

private theorem ite_true_eq {α : Sort _} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_false_eq {α : Sort _} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem q_add_three_lt_pow75 {ℓ w n_red qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    q + 3 < 2 ^ 75 := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hw2 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hWin.2
  have hK : ramTimeK = 65536 := rfl
  have hTime : 65536 * ratchetCostBudgetN (q + 2) (qep + 1) ≤ sessionRAMTimeMax ℓ qep q n_red := by
    simp only [sessionRAMTimeMax, ramTime, hK]
    omega
  have hRat : 2 ^ 26 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    have hEq : ratchetCostBudgetN (q + 2) (qep + 1) =
        2 ^ 12 * (q + 3) ^ 2 * (maxForwardJumps + bits (qep + 1)) := rfl
    rw [hEq]
    have hM : 2 ^ 14 ≤ maxForwardJumps + bits (qep + 1) := by
      dsimp only [maxForwardJumps]; omega
    have h1 : 2 ^ 12 * (q + 3) ^ 2 * 2 ^ 14 ≤
        2 ^ 12 * (q + 3) ^ 2 * (maxForwardJumps + bits (qep + 1)) :=
      Nat.mul_le_mul_left _ hM
    have h2 : 2 ^ 26 * (q + 3) ^ 2 = 2 ^ 12 * (q + 3) ^ 2 * 2 ^ 14 := by ring
    omega
  have hSq : 2 ^ 43 * (q + 3) ^ 2 < 2 ^ 192 := by
    have h1 : 2 * (65536 * (2 ^ 26 * (q + 3) ^ 2)) = 2 ^ 43 * (q + 3) ^ 2 := by ring
    have h2 : 2 * (65536 * (2 ^ 26 * (q + 3) ^ 2)) ≤ 2 * (65536 * ratchetCostBudgetN (q + 2) (qep + 1)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 65536 hRat)
    omega
  by_contra hge
  have hle : 2 ^ 75 ≤ q + 3 := Nat.le_of_not_lt hge
  have hsq_le : (2 ^ 75) ^ 2 ≤ (q + 3) ^ 2 := Nat.pow_le_pow_left hle 2
  have hpow : 2 ^ 43 * (2 ^ 75) ^ 2 ≤ 2 ^ 43 * (q + 3) ^ 2 := Nat.mul_le_mul_left _ hsq_le
  have hbig : 2 ^ 192 ≤ 2 ^ 43 * (2 ^ 75) ^ 2 := by norm_num
  omega

private theorem bits_le_200_of_lt_pow76 {x : ℕ} (hx : x < 2 ^ 76) : bits x ≤ 200 :=
  bits_le_of_lt_two_pow (by decide) (by
    have h : 2 ^ 76 ≤ 2 ^ 200 := by norm_num
    omega)

/-! Generic `compSampCount` bounds for `CryptoGames.SM.Engine` combinators. -/
section EngineSamp

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

private theorem compSampCount_eq_sqWeight {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface S T} (sQ : I.smp.Samp → ℕ) :
    ∀ {Γ : List (ReductionDsl.Ty S)} {t : ReductionDsl.Ty S} (c : ReductionDsl.Comp O I Γ t),
      compSampCount sQ c = TightAdviceMacro.compSQWeight sQ (fun _ => 0) c
  | _, _, .ret _ | _, _, .query _ _ | _, _, .sample _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compSampCount, TightAdviceMacro.compSQWeight]
      rw [compSampCount_eq_sqWeight sQ c, compSampCount_eq_sqWeight sQ k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSampCount_eq_sqWeight sQ b

/-- `redPRNGAuthBucketHybridProg` uses zero `CKASamp.i` samples. -/
private theorem compSampCount_redPRNGAuthBucketHybridProg_eq_zero
    (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    let P := Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.redPRNGAuthBucketHybridProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip tL t
    compSampCount ckaSampQ P.init + compSampCount ckaSampQ P.handle +
      compSampCount ckaSampQ P.finish = 0 := by
  intro P
  rw [compSampCount_eq_sqWeight ckaSampQ P.init, compSampCount_eq_sqWeight ckaSampQ P.handle,
    compSampCount_eq_sqWeight ckaSampQ P.finish,
    TightAdviceAstBridge.compSQWeight_eq_ast ckaSampQ _ P.init,
    TightAdviceAstBridge.compSQWeight_eq_ast ckaSampQ _ P.handle,
    TightAdviceAstBridge.compSQWeight_eq_ast ckaSampQ _ P.finish]
  dsimp only [P]
  cases tL <;> auto_ast

/-- `redFSPrivUniProg` uses at most `6` `CKASamp.i` samples (`2` in `init`, `4` in `handle`, `0` in `finish`). -/
private theorem compSampCount_redFSPrivUniProg_le (L B Δcka qep maxSkip t : ℕ) :
    let P := CryptoGames.SM.Construction.redFSPrivUniProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip t
    compSampCount ckaSampQ P.init + compSampCount ckaSampQ P.handle +
      compSampCount ckaSampQ P.finish ≤ 6 := by
  intro P
  rw [compSampCount_eq_sqWeight ckaSampQ P.init, compSampCount_eq_sqWeight ckaSampQ P.handle,
    compSampCount_eq_sqWeight ckaSampQ P.finish,
    TightAdviceAstBridge.compSQWeight_eq_ast ckaSampQ _ P.init,
    TightAdviceAstBridge.compSQWeight_eq_ast ckaSampQ _ P.handle,
    TightAdviceAstBridge.compSQWeight_eq_ast ckaSampQ _ P.finish]
  dsimp only [P]
  auto_ast

/-- `redFSPrivUniCoinProg` shares `init` and `handle` with `redFSPrivUniProg` (`≤ 6` `CKASamp.i` samples). -/
private theorem compSampCount_redFSPrivUniCoinProg_le (L B Δcka qep maxSkip t : ℕ) :
    let P := CryptoGames.SM.Construction.redFSPrivUniCoinProg
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip t
    compSampCount ckaSampQ P.init + compSampCount ckaSampQ P.handle +
      compSampCount ckaSampQ P.finish ≤ 6 :=
  compSampCount_redFSPrivUniProg_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) L B Δcka qep maxSkip t

end EngineSamp

/-- Helper converting a `cWeight ≤ W` bound into a `compQCount ≤ W / 99820` bound. -/
private theorem ckaRedQCount_le_of_cw {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} (hOpEq : O.Op = CryptoGames.CKA.CKAOp)
    (hSmpEq : I.smp.Samp = CryptoGames.CKA.CKASamp)
    (R : ReductionDsl.CostedReduction O I G Cd rIn aIn aOut out) (W : ℕ)
    (hCW : cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) R.init +
      cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) R.handle +
      cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) R.finish ≤ W) :
    compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.init +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.handle +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.finish ≤
      W / 99820 := by
  have h1 := ckaQCount_le_cWeight hOpEq hSmpEq R.init
  have h2 := ckaQCount_le_cWeight hOpEq hSmpEq R.handle
  have h3 := ckaQCount_le_cWeight hOpEq hSmpEq R.finish
  have hSum : 99820 * (compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.init +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.handle +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.finish) ≤ W := by
    have h123 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [← Nat.mul_add, ← Nat.mul_add] at h123
    exact h123.trans hCW
  omega

/-- Helper converting `(cWeight ≤ W, compSampCount ≤ S)` into `compQCount ≤ W / 188066 + S`. -/
private theorem ckaRedQCount_le_of_cw_and_samp {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} (hOpEq : O.Op = CryptoGames.CKA.CKAOp)
    (hSmpEq : I.smp.Samp = CryptoGames.CKA.CKASamp)
    (R : ReductionDsl.CostedReduction O I G Cd rIn aIn aOut out) (W Sc : ℕ)
    (hCW : cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) R.init +
      cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) R.handle +
      cWeight (fun o => ckaOpL (hOpEq ▸ o)) (fun o => ckaOpW (hOpEq ▸ o))
        (fun s => ckaSampL (hSmpEq ▸ s)) (fun _ => 1150) R.finish ≤ W)
    (hSc : compSampCount (fun s => ckaSampQ (hSmpEq ▸ s)) R.init +
      compSampCount (fun s => ckaSampQ (hSmpEq ▸ s)) R.handle +
      compSampCount (fun s => ckaSampQ (hSmpEq ▸ s)) R.finish ≤ Sc) :
    compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.init +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.handle +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun s => ckaSampQ (hSmpEq ▸ s)) (fun _ => 1) R.finish ≤
      W / 188066 + Sc := by
  rw [compQCount_split_samp _ _ _ R.init, compQCount_split_samp _ _ _ R.handle,
    compQCount_split_samp _ _ _ R.finish]
  have h1 := ckaQCount_noSampI_le_cWeight hOpEq hSmpEq R.init
  have h2 := ckaQCount_noSampI_le_cWeight hOpEq hSmpEq R.handle
  have h3 := ckaQCount_noSampI_le_cWeight hOpEq hSmpEq R.finish
  have hSum : 188066 * (compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.init +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.handle +
      compQCount (fun o => ckaOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.finish) ≤ W := by
    have h123 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [← Nat.mul_add, ← Nat.mul_add] at h123
    exact h123.trans hCW
  omega

private theorem smRedQCount_le_of_qfLen {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} (hOpEq : O.Op = CryptoGames.SM.SMOp)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) (hqW : ∀ g, 1115 ≤ qW g)
    (R : ReductionDsl.CostedReduction O I G Cd rIn aIn aOut out) (W : ℕ)
    (hQF : qfCompLen (fun o => TightAdviceFig8Macros.smQOp (hOpEq ▸ o))
          (fun o => TightAdviceFig8Macros.smTOpL (hOpEq ▸ o))
          (fun o => TightAdviceFig8Macros.smMOpL (hOpEq ▸ o)) sW qW R.init +
        qfCompLen (fun o => TightAdviceFig8Macros.smQOp (hOpEq ▸ o))
          (fun o => TightAdviceFig8Macros.smTOpL (hOpEq ▸ o))
          (fun o => TightAdviceFig8Macros.smMOpL (hOpEq ▸ o)) sW qW R.handle +
        qfCompLen (fun o => TightAdviceFig8Macros.smQOp (hOpEq ▸ o))
          (fun o => TightAdviceFig8Macros.smTOpL (hOpEq ▸ o))
          (fun o => TightAdviceFig8Macros.smMOpL (hOpEq ▸ o)) sW qW R.finish ≤ W) :
    compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.init +
      compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.handle +
      compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.finish ≤ W / 1115 := by
  have h1 := smQCount_le_qfCompLen hOpEq sW qW hqW R.init
  have h2 := smQCount_le_qfCompLen hOpEq sW qW hqW R.handle
  have h3 := smQCount_le_qfCompLen hOpEq sW qW hqW R.finish
  have hSum : 1115 * (compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.init +
      compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.handle +
      compQCount (fun o => smOpQ (hOpEq ▸ o)) (fun _ => 0) (fun _ => 1) R.finish) ≤ W := by
    have h123 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    rw [← Nat.mul_add, ← Nat.mul_add] at h123
    exact h123.trans hQF
  omega

end SampHelpers

/-! ### §1. Raw `(red1QSites, red1HSites)` Bounds & `tight33` Caps for All 10 `Fig8` Reductions -/

section TightFig8Sites

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-! #### #1 `challSim` (`XS`: `qS ≤ 86, hS ≤ 89`, `162,812,813 ≤ 170,000,000`) -/

theorem dynFig8ChallSim_sites_le
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) xS
    red1QSites T ≤ 86 ∧ red1HSites T ≤ 89 := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbq : bits q ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) _ (queryCountsOK_f8SessQueryCode_opCap _ _ _) _ xS ?_
  have hCore : ∀ qepR, qepR ≤ q + 5 →
      Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core.fig8RedQCount
        (I := fig8SmIface ℓ Pt)
        (dynFig8SingleRed (I₂ := fig8SmIface ℓ Pt)
          (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
            (CryptoGames.SM.challSimProg q (2 + 1) qepR))) ≤ 86 := by
    intro qepR hqepR
    have hbqep : bits qepR ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
    refine (fig8RedQCount_dynFig8SingleRed_le (I := fig8SmIface ℓ Pt) _).trans
      ((fig8RedQCount_compileSmAtomic_le _ _).trans ?_)
    exact (smRedQCount_le_of_qfLen rfl smSampL smQueryL (fun g => by cases g <;> decide) _ 97000
      (challSimProg_tight q qepR hbq hbqep).1).trans (by decide)
  dsimp only [dynFig8ChallSim]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact hCore (qep + 1) (by omega)
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    exact hCore (q + 4 + 1) (by omega)

theorem dynFig8ChallSim_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
        (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) xS) := by
  have hSt := dynFig8ChallSim_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam xS
  have hSi := dynFig8ChallSim_sites_le hWin hW C K Dh encPt encT decT lam xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #2 `privRedB` (`XS`: `qS ≤ 86, hS ≤ 89`, `162,812,813 ≤ 170,000,000`) -/

theorem dynFig8PrivRedB_sites_le
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS
    red1QSites T ≤ 86 ∧ red1HSites T ≤ 89 := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbq : bits q ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) _ (queryCountsOK_f8SessQueryCode_opCap _ _ _) _ xS ?_
  have hReal : ∀ qepR, qepR ≤ q + 5 → i < qepR + 1 →
      Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8Core.fig8RedQCount
        (I := fig8SmIface ℓ Pt)
        (dynFig8SingleRed (I₂ := fig8SmIface ℓ Pt)
          (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
            (CryptoGames.SM.privRedBProg q (2 + 1) qepR i))) ≤ 86 := by
    intro qepR hqepR hiR
    have hbqep : bits qepR ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
    have hbi : bits i ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
    refine (fig8RedQCount_dynFig8SingleRed_le (I := fig8SmIface ℓ Pt) _).trans
      ((fig8RedQCount_compileSmAtomic_le _ _).trans ?_)
    exact (smRedQCount_le_of_qfLen rfl smSampL smQueryL (fun g => by cases g <;> decide) _ 97000
      (privRedBProg_tight q qepR i hbq hbqep hbi).1).trans (by decide)
  dsimp only [dynFig8PrivRedB]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact hReal (qep + 1) (by omega) (by omega)
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    split_ifs with hci
    · exact hReal (q + 4 + 1) (by omega) (by omega)
    · exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8PrivRedB_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
        (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) := by
  have hSt := dynFig8PrivRedB_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  have hSi := dynFig8PrivRedB_sites_le hWin hW C K Dh encPt encT decT lam i hi xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #3 `redCKAAuth` (`M1`: `qS ≤ 3205, hS ≤ 3208`, `1,611,641,035 ≤ 1,620,000,000`) -/

theorem dynFig8RedCKAAuth_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
      (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) xS
    red1QSites T ≤ 3205 ∧ red1HSites T ≤ 3208 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) _
    (by dsimp only [ckaQC]; let _ : Inhabited Pt := ⟨0⟩; exact queryCountsOK_ckaSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedCKAAuth]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compileCkaAtomic_le _ _ _).trans
        ((ckaRedQCount_le_of_cw rfl rfl _ 320000000
          (redCKAAuthBucketProg_cw_le _ _ _ _ _ _)).trans (by decide)))
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    by_cases hm : tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1)
    · rw [ite_true_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compileCkaAtomic_le _ _ _).trans
          ((ckaRedQCount_le_of_cw rfl rfl _ 320000000
            (redCKAAuthBucketProg_cw_le _ _ _ _ _ _)).trans (by decide)))
    · rw [ite_false_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8RedCKAAuth_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep + 2)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) xS) := by
  have hSt := dynFig8RedCKAAuth_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL xS
  have hSi := dynFig8RedCKAAuth_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam tL xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #4 `redPRNGAuth` (`M1`: `qS ≤ 3349, hS ≤ 3352`, `1,612,553,707 ≤ 1,620,000,000`) -/

theorem dynFig8RedPRNGAuth_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
      (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) xS
    red1QSites T ≤ 3349 ∧ red1HSites T ≤ 3352 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt) _ (queryCountsOK_prngSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedPRNGAuth]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compilePrngAtomic_le _ _ _).trans
        ((ckaRedQCount_le_of_cw_and_samp rfl rfl _ 630000000 0
          (redPRNGAuthBucketHybridProg_cw_le _ _ _ _ _ _ _)
          (compSampCount_redPRNGAuthBucketHybridProg_eq_zero _ _ _ _ _ _ _).le).trans (by decide)))
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    by_cases hm : tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1) ∧
        t ∈ Finset.Ico (healEpoch tL) (q + 4 + 1 + 2)
    · rw [ite_true_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compilePrngAtomic_le _ _ _).trans
          ((ckaRedQCount_le_of_cw_and_samp rfl rfl _ 630000000 0
            (redPRNGAuthBucketHybridProg_cw_le _ _ _ _ _ _ _)
            (compSampCount_redPRNGAuthBucketHybridProg_eq_zero _ _ _ _ _ _ _).le).trans
            (by decide)))
    · rw [ite_false_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8RedPRNGAuth_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
        (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) xS) := by
  have hSt := dynFig8RedPRNGAuth_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL t ht xS
  have hSi := dynFig8RedPRNGAuth_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam tL t xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #5 `redFSAuth` (`M1`: `qS ≤ 3010, hS ≤ 3013`, `1,610,405,125 ≤ 1,620,000,000`) -/

theorem dynFig8RedFSAuth_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) xS
    red1QSites T ≤ 3010 ∧ red1HSites T ≤ 3013 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) _ (queryCountsOK_fsSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedFSAuth, dynFig8RedFSAuthExt]
  by_cases hqep : qep ≤ q + 4
  · rw [ite_true_eq hqep]
    have hEq : fig8RedFSAuthRawExt (Pt := Pt) ℓ C Dh encPt encT lam (qep + 1) q stage la j tL t =
        compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la
          ((q + 1) * (t - healEpoch tL) + j) (qep + 1) (min (2 * q) (q + 2))
          ((q + 1) * (maxForwardJumps + 1)) _ := rfl
    rw [hEq]
    exact (fig8RedQCount_elimDynRed_compileFsMultiAtomicExt_of_srcBounds stage la
      ((q + 1) * (t - healEpoch tL) + j) (qep + 1) (min (2 * q) (q + 2))
      ((q + 1) * (maxForwardJumps + 1)) 450000 200000 927000 2820000 6050 460 1 _
      (redFSAuthMultiBucketProg_srcBounds (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep + 1)
        maxForwardJumps ((q + 1) * (maxForwardJumps + 1)) (decide (j = 0)) la tL
        (decide (CryptoGames.Party.senderOf t == .A)))).trans (by decide)
  · rw [ite_false_eq hqep]
    by_cases hcl : tL ∈ admissibleLastLeakGuesses (2 + 1) ((q + 4 + 1) + 1) ∧
        t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2)
    · rw [ite_true_eq hcl]
      have hEq : fig8RedFSAuthRawExt (Pt := Pt) ℓ C Dh encPt encT lam (q + 4 + 1) q stage la j tL t =
          compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la
            ((q + 1) * (t - healEpoch tL) + j) (q + 4 + 1) (min (2 * q) (q + 2))
            ((q + 1) * (maxForwardJumps + 1)) _ := rfl
      rw [hEq]
      exact (fig8RedQCount_elimDynRed_compileFsMultiAtomicExt_of_srcBounds stage la
        ((q + 1) * (t - healEpoch tL) + j) (q + 4 + 1) (min (2 * q) (q + 2))
        ((q + 1) * (maxForwardJumps + 1)) 450000 200000 927000 2820000 6050 460 1 _
        (redFSAuthMultiBucketProg_srcBounds (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1
          (q + 4 + 1) maxForwardJumps ((q + 1) * (maxForwardJumps + 1)) (decide (j = 0)) la tL
          (decide (CryptoGames.Party.senderOf t == .A)))).trans (by decide)
    · rw [ite_false_eq hcl, fig8RedQCount_elimDynRed_liftStaticRed_dummyFig8SmRed_eq]
      exact Nat.zero_le _

theorem dynFig8RedFSAuth_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (hj : j ≤ q)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) xS) := by
  have hSt := dynFig8RedFSAuth_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL
    htL t ht xS
  have hSi := dynFig8RedFSAuth_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam stage la j tL t xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #6 `redCKAPriv` (`M1`: `qS ≤ 3706, hS ≤ 3709`, `1,614,816,373 ≤ 1,620,000,000`) -/

theorem dynFig8RedCKAPriv_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (i : ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
      (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS
    red1QSites T ≤ 3706 ∧ red1HSites T ≤ 3709 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) _
    (by dsimp only [ckaQC]; let _ : Inhabited Pt := ⟨0⟩; exact queryCountsOK_ckaSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedCKAPriv]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compileCkaAtomic_le _ _ _).trans
        ((ckaRedQCount_le_of_cw rfl rfl _ 370000000
          (redCKAPrivProg_cw_le _ _ _ _ _ _ _)).trans (by decide)))
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    by_cases hm : i < q + 4 + 1 + 1
    · rw [ite_true_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compileCkaAtomic_le _ _ _).trans
          ((ckaRedQCount_le_of_cw rfl rfl _ 370000000
            (redCKAPrivProg_cw_le _ _ _ _ _ _ _)).trans (by decide)))
    · rw [ite_false_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8RedCKAPriv_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) := by
  have hSt := dynFig8RedCKAPriv_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  have hSi := dynFig8RedCKAPriv_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam tL i xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #7 `redCKAPrivU` (`M1`: `qS ≤ 3706, hS ≤ 3709`, `1,614,816,373 ≤ 1,620,000,000`) -/

theorem dynFig8RedCKAPrivU_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (i : ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
      (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS
    red1QSites T ≤ 3706 ∧ red1HSites T ≤ 3709 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) _
    (by dsimp only [ckaQC]; let _ : Inhabited Pt := ⟨0⟩; exact queryCountsOK_ckaSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedCKAPrivU]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compileCkaAtomic_le _ _ _).trans
        ((ckaRedQCount_le_of_cw rfl rfl _ 370000000
          (redCKAPrivUProg_cw_le _ _ _ _ _ _ _)).trans (by decide)))
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    by_cases hm : i < q + 4 + 1 + 1
    · rw [ite_true_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compileCkaAtomic_le _ _ _).trans
          ((ckaRedQCount_le_of_cw rfl rfl _ 370000000
            (redCKAPrivUProg_cw_le _ _ _ _ _ _ _)).trans (by decide)))
    · rw [ite_false_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8RedCKAPrivU_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) := by
  have hSt := dynFig8RedCKAPrivU_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  have hSi := dynFig8RedCKAPrivU_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam tL i xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #8 `redPRNGPriv` (`M1`: `qS ≤ 3506, hS ≤ 3509`, `1,613,548,773 ≤ 1,620,000,000`) -/

theorem dynFig8RedPRNGPriv_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (i : ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
      (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS
    red1QSites T ≤ 3506 ∧ red1HSites T ≤ 3509 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (prngTargetIface ℓ Pt) _ (queryCountsOK_prngSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedPRNGPriv]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compilePrngAtomic_le _ _ _).trans
        ((ckaRedQCount_le_of_cw rfl rfl _ 350000000
          (redPRNGPrivProg_cw_le _ _ _ _ _ _ _)).trans (by decide)))
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    by_cases hm : i < q + 4 + 1 + 1
    · rw [ite_true_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compilePrngAtomic_le _ _ _).trans
          ((ckaRedQCount_le_of_cw rfl rfl _ 350000000
            (redPRNGPrivProg_cw_le _ _ _ _ _ _ _)).trans (by decide)))
    · rw [ite_false_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8RedPRNGPriv_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
        (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) := by
  have hSt := dynFig8RedPRNGPriv_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  have hSi := dynFig8RedPRNGPriv_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam tL i xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #9 `redFSPriv` (`M1`: `qS ≤ 3249, hS ≤ 3252`, `1,611,919,907 ≤ 1,620,000,000`) -/

theorem dynFig8RedFSPriv_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS
    red1QSites T ≤ 3249 ∧ red1HSites T ≤ 3252 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) _ (queryCountsOK_fsSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedFSPriv]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compileFsAtomic_le _ _ _).trans
        ((ckaRedQCount_le_of_cw_and_samp rfl rfl _ 610000000 6
          (redFSPrivUniProg_cw_le _ _ _ _ _ _)
          (compSampCount_redFSPrivUniProg_le _ _ _ _ _ _)).trans (by decide)))
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    by_cases hm : i < q + 4 + 1 + 1
    · rw [ite_true_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compileFsAtomic_le _ _ _).trans
          ((ckaRedQCount_le_of_cw_and_samp rfl rfl _ 610000000 6
            (redFSPrivUniProg_cw_le _ _ _ _ _ _)
            (compSampCount_redFSPrivUniProg_le _ _ _ _ _ _)).trans (by decide)))
    · rw [ite_false_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8RedFSPriv_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) := by
  have hSt := dynFig8RedFSPriv_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  have hSi := dynFig8RedFSPriv_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam i xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! #### #10 `redFSPrivCoin` (`M1`: `qS ≤ 3249, hS ≤ 3252`, `1,611,919,907 ≤ 1,620,000,000`) -/

theorem dynFig8RedFSPrivCoin_sites_le
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS
    red1QSites T ≤ 3249 ∧ red1HSites T ≤ 3252 := by
  refine compileDynFig8Red_sites_le hWin (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) _ (queryCountsOK_fsSessQueryCode_opCap _ _ _) _ xS ?_
  dsimp only [dynFig8RedFSPrivCoin]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · rw [ite_true_eq hcl, v1SessionRedsHaltedRaw_fig8]
    exact (fig8RedQCount_dynFig8SingleRed_le _).trans
      ((fig8RedQCount_compileFsAtomic_le _ _ _).trans
        ((ckaRedQCount_le_of_cw_and_samp rfl rfl _ 610000000 6
          (redFSPrivUniCoinProg_cw_le _ _ _ _ _ _)
          (compSampCount_redFSPrivUniCoinProg_le _ _ _ _ _ _)).trans (by decide)))
  · rw [ite_false_eq hcl]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    by_cases hm : i < q + 4 + 1 + 1
    · rw [ite_true_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        ((fig8RedQCount_compileFsAtomic_le _ _ _).trans
          ((ckaRedQCount_le_of_cw_and_samp rfl rfl _ 610000000 6
            (redFSPrivUniCoinProg_cw_le _ _ _ _ _ _)
            (compSampCount_redFSPrivUniCoinProg_le _ _ _ _ _ _)).trans (by decide)))
    · rw [ite_false_eq hm]
      exact (fig8RedQCount_dynFig8SingleRed_le _).trans
        (by rw [fig8RedQCount_dummyFig8SmRed_eq]; exact Nat.zero_le _)

theorem dynFig8RedFSPrivCoin_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierM1_B sessRelocBudget_tight33.tierM1_I
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) := by
  have hSt := dynFig8RedFSPrivCoin_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  have hSi := dynFig8RedFSPrivCoin_sites_le (ℓ := ℓ) (qep := qep) (q := q) (n_red := n_red) hWin C K Dh
    encPt encT decT lam i xS
  exact red1RelocCap_relocTight_of_sites hSt.1 hSt.2 hSi.1 hSi.2
    (by decide) (by decide)

/-! ### §2. Complete `10 / 10` `Fig8RedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33` Bundle -/

/-- **Complete `10 / 10` site-aware `2 ^ 33` (`1` GiB) relocation caps for `dynFig8CompiledReds`**
(valid for all `xS : ℕ`, with zero extra hypotheses beyond `(hWin, hℓ, hW, hPt)`). -/
theorem dynFig8CompiledReds_tight33
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (xS : ℕ := dynFig8XS ℓ n_red q) :
    Fig8RedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33 qep q
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q xS) where
  challSim := dynFig8ChallSim_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam xS
  privRedB i hi := dynFig8PrivRedB_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  redCKAAuth tL htL :=
    dynFig8RedCKAAuth_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL xS
  redPRNGAuth tL t htL ht :=
    dynFig8RedPRNGAuth_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL t ht xS
  redFSAuth stage la j tL t htL ht hj :=
    dynFig8RedFSAuth_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL htL t ht xS
  redCKAPriv tL i hi htL :=
    dynFig8RedCKAPriv_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redCKAPrivU tL i hi htL :=
    dynFig8RedCKAPrivU_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redPRNGPriv tL i hi htL :=
    dynFig8RedPRNGPriv_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redFSPriv i hi :=
    dynFig8RedFSPriv_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  redFSPrivCoin i hi :=
    dynFig8RedFSPrivCoin_tight33 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS

/-- Corollary discharging `ptBitsOf Pt ≤ 512` directly from the headline premise
`∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k`. -/
theorem dynFig8CompiledReds_tight33_of_hPtF
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (xS : ℕ := dynFig8XS ℓ n_red q) :
    Fig8RedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33 qep q
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q xS) :=
  dynFig8CompiledReds_tight33 hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam xS

end TightFig8Sites

end Computational.Proofs.WordRAM.Session.TightAdviceSitesFig8
