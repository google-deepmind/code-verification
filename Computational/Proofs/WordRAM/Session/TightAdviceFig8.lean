/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red and dynFig8CompiledReds appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget  -- proof-setup: allow-public-import SessChainBudget and Red1StaticCap appear in exported theorem signatures
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.TightAdviceFig8BucketEngine
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros
import Computational.Proofs.WordRAM.Session.TightAdviceFig8MultiEngine
import Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine
import Computational.Proofs.WordRAM.Session.TightAdviceQC
import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros
import Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-!
# Tight `2 ^ 36` Static `(ramProgramBits, length)` Caps for All 10 `Fig8` Reductions (`Session/TightAdviceFig8`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Closes all 10 `Fig8` fields of `SessRedsStaticCapsAt SessChainBudget.tight36 qep q` on
`dynFig8CompiledReds` with **zero extra hypotheses** beyond the headline premises
`(hWin, hℓ, hW, hPt)` (valid for all `xS : ℕ`):
* **XS** (`≤ 100M` bits, `≤ 140k` instrs): `challSim`, `privRedB`
* **M1** (`≤ 900M` bits, `≤ 1,560k` instrs): `redCKAAuth`, `redPRNGAuth`, `redFSAuth`,
  `redCKAPriv`, `redCKAPrivU`, `redPRNGPriv`, `redFSPriv`, `redFSPrivCoin`
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_fig8)
open CryptoVerification.E2E.RAM (CkaG Fig8G Fig8RAMReds FsG PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow ramTime ramTimeK)
open ReductionDsl (atomicSig bits ckaTargetIface fig8SmIface fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim
  dynFig8PrivRedB dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU dynFig8RedFSPriv
  dynFig8RedFSPrivCoin dynFig8RedPRNGAuth dynFig8RedPRNGPriv dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt
  dynFig8RedFSAuthExt_inst fig8RedFSAuthRawExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red dynFig8CompiledReds
  dynFig8XS)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8QC fsQC prngQC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fsAnsCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8BucketEngine (redCKAAuthBucketProg_cw_le
  redPRNGAuthBucketHybridProg_cw_le)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (ckaQC_caps_tight
  compileDynFig8Red_cw_tight compileDynFig8Red_tight dynFig8SingleRed_litW_le
  dynFig8SingleRed_litW_le_211M elimDynRed_fig8_litW_le_211M fig8QC_caps_tight fsQC_caps_tight
  prngQC_caps_tight)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Hooks (redCKAPrivProg_cw_le
  redCKAPrivUProg_cw_le redFSPrivUniCoinProg_cw_le redFSPrivUniProg_cw_le redPRNGPrivProg_cw_le)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (
  dynFig8SingleRed_compileCkaAtomic_cw_le dynFig8SingleRed_compileFsAtomic_cw_le
  dynFig8SingleRed_compilePrngAtomic_cw_le dynFig8SingleRed_compileSmAtomic_tight
  dynFig8SingleRed_dummyFig8SmRed_cw_le redOps_compileCkaAtomic_smallHmac
  redOps_compileFsAtomic_smallHmac redOps_compilePrngAtomic_smallHmac
  redOps_compileSmAtomic_smallHmac redOps_dummyFig8SmRed_smallHmac redOps_dynFig8SingleRed_smallHmac)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8MultiEngine (
  redFSAuthMultiBucketProg_srcBounds)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8SimEngine (challSimProg_tight
  privRedBProg_tight)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (f8ChalTagLen)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (
  elimDynRed_compileFsMultiAtomicExt_tight_le elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (
  ckaSessQueryCode_opCap_clamp_queryLBy_sharp f8SessQueryCode_opCap_clamp_queryLBy_sharp
  fsSessQueryCode_opCap_clamp_queryLBy_sharp prngSessQueryCode_opCap_clamp_queryLBy_sharp)

namespace Computational.Proofs.WordRAM.Session.TightAdviceFig8

/-- Record packaging the 10 `Fig8` static `(ramProgramBits, length)` fields of
`SessRedsStaticCapsAt B qep q` on `F : Fig8RAMReds`. -/
structure Fig8RedsStaticCapsAt (B : SessChainBudget) (qep q : ℕ) (F : Fig8RAMReds) : Prop where
  challSim : Red1StaticCap B.tierXS_B B.tierXS_L F.challSim
  privRedB : ∀ i < qep + 2, Red1StaticCap B.tierXS_B B.tierXS_L (F.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    Red1StaticCap B.tierM1_B B.tierM1_L (F.redCKAAuth tL)
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1StaticCap B.tierM1_B B.tierM1_L (F.redPRNGAuth tL t)
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q → Red1StaticCap B.tierM1_B B.tierM1_L (F.redFSAuth stage la j tL t)
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap B.tierM1_B B.tierM1_L (F.redCKAPriv tL i)
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap B.tierM1_B B.tierM1_L (F.redCKAPrivU tL i)
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap B.tierM1_B B.tierM1_L (F.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, Red1StaticCap B.tierM1_B B.tierM1_L (F.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, Red1StaticCap B.tierM1_B B.tierM1_L (F.redFSPrivCoin i)

section TightFig8Proofs

variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-! ### §0. Width-Derived Bounds on `q`, Clamped `qep`, and `B0` -/

private theorem q_add_three_lt_pow75 (hWin : RAMWordWindow w)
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

private theorem b0_lt_pow95 (hq : q + 3 < 2 ^ 75) :
    (q + 1) * (maxForwardJumps + 1) < 2 ^ 95 := by
  have h1 : q + 1 < 2 ^ 75 := by omega
  have h2 : maxForwardJumps + 1 < 2 ^ 20 := by dsimp only [maxForwardJumps]; norm_num
  have h3 : (q + 1) * (maxForwardJumps + 1) < 2 ^ 75 * 2 ^ 20 :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have h4 : 2 ^ 75 * 2 ^ 20 = 2 ^ 95 := by norm_num
  omega

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem compLitW_dummyFig8SmRed {ι : Type} {T : OracleSpec ι}
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) (I : ReductionDsl.Iface (atomicSig ℓ Pt) T) :
    let R := dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam I
    compLitW R.init + compLitW R.handle + compLitW R.finish = 0 := by
  dsimp only [dummyFig8SmRed, compLitW, Computational.Proofs.WordRAM.Compile.CodeSize.exprLitW]

private theorem f8ChalTagLen_pos (g : ReductionDsl.SMTag) : 1 ≤ f8ChalTagLen g := by
  cases g <;> decide

/-! ### §1. Two `XS`-Tier Simulators (`challSim`, `privRedB`) -/

/-- **#1 `challSim` tight `XS` cap (`≤ 100M` bits, `≤ 140k` instrs)** (valid for all `xS : ℕ`). -/
theorem dynFig8ChallSim_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
        (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) xS) := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbq : bits q ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
  have hCore : ∀ (qepR : ℕ), qepR ≤ q + 5 →
      Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
        (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
          (pos_of_ramWordWindow hWin) n_red q
          (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin) n_red q)
          (dynFig8SingleRed
            (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
              (CryptoGames.SM.challSimProg q (2 + 1) qepR))) xS) := by
    intro qepR hqepR
    have hbqep : bits qepR ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
    have hTr := dynFig8SingleRed_compileSmAtomic_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ
      (idsOf defaultIdKey defaultIdKey)
      (CryptoGames.SM.challSimProg q (2 + 1) qepR)
    refine compileDynFig8Red_tight (Lcap := 100600) (WopCap := 215000) (litCap := 93000)
      hWin hℓ hW hPt C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q)
      f8ChalTagLen f8ChalTagLen_pos _ xS
      (redOps_dynFig8SingleRed_smallHmac (redOps_compileSmAtomic_smallHmac _ _))
      (fig8QC_caps_tight hWin hℓ hW hPt C K Dh encPt encT decT lam)
      (f8SessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        (fig8AnsCap ℓ q n_red))
      ?_ ?_ ?_
      (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
      (by dsimp only [SessChainBudget.tight36]; decide)
    · exact hTr.1.trans (Nat.add_le_add_right (challSimProg_tight q qepR hbq hbqep).1 3600)
    · exact hTr.2.1.trans (Nat.add_le_add_right (challSimProg_tight q qepR hbq hbqep).2.1 15000)
    · exact hTr.2.2.trans (Nat.mul_le_mul_left 3 (challSimProg_tight q qepR hbq hbqep).2.2)
  dsimp only [dynFig8ChallSim]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · simp only [hcl, ↓reduceIte]
    rw [v1SessionRedsHaltedRaw_fig8]
    exact hCore (qep + 1) (by omega)
  · simp only [hcl, ↓reduceIte]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    exact hCore (q + 4 + 1) (by omega)

/-- **#2 `privRedB` tight `XS` cap (`≤ 100M` bits, `≤ 140k` instrs)** (valid for all `xS : ℕ`). -/
theorem dynFig8PrivRedB_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q
        (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hbq : bits q ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
  have hReal : ∀ (qepR : ℕ), qepR ≤ q + 5 → i < qepR + 1 →
      Red1StaticCap SessChainBudget.tight36.tierXS_B SessChainBudget.tight36.tierXS_L
        (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
          (pos_of_ramWordWindow hWin) n_red q
          (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin) n_red q)
          (dynFig8SingleRed
            (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
              (CryptoGames.SM.privRedBProg q (2 + 1) qepR i))) xS) := by
    intro qepR hqepR hiR
    have hbqep : bits qepR ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
    have hbi : bits i ≤ 200 := bits_le_200_of_lt_pow76 (by omega)
    have hTr := dynFig8SingleRed_compileSmAtomic_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ
      (idsOf defaultIdKey defaultIdKey)
      (CryptoGames.SM.privRedBProg q (2 + 1) qepR i)
    refine compileDynFig8Red_tight (Lcap := 100600) (WopCap := 215000) (litCap := 93000)
      hWin hℓ hW hPt C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q)
      f8ChalTagLen f8ChalTagLen_pos _ xS
      (redOps_dynFig8SingleRed_smallHmac (redOps_compileSmAtomic_smallHmac _ _))
      (fig8QC_caps_tight hWin hℓ hW hPt C K Dh encPt encT decT lam)
      (f8SessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        (fig8AnsCap ℓ q n_red))
      ?_ ?_ ?_
      (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
      (by dsimp only [SessChainBudget.tight36]; decide)
    · exact hTr.1.trans (Nat.add_le_add_right (privRedBProg_tight q qepR i hbq hbqep hbi).1 3600)
    · exact hTr.2.1.trans
        (Nat.add_le_add_right (privRedBProg_tight q qepR i hbq hbqep hbi).2.1 15000)
    · exact hTr.2.2.trans (Nat.mul_le_mul_left 3 (privRedBProg_tight q qepR i hbq hbqep hbi).2.2)
  dsimp only [dynFig8PrivRedB]
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  by_cases hcl : qep ≤ q + 4
  · simp only [hcl, ↓reduceIte]
    rw [v1SessionRedsHaltedRaw_fig8]
    exact hReal (qep + 1) (by omega) (by omega)
  · simp only [hcl, ↓reduceIte]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    rw [v1SessionRedsHaltedRaw_fig8]
    split_ifs with hci
    · exact hReal (q + 4 + 1) (by omega) (by omega)
    · have hLit0 := dynFig8SingleRed_litW_le (K := K) (decT := decT) (W := Fig8G Pt ℓ)
        (I := fig8SmIface ℓ Pt)
        (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (fig8SmIface ℓ Pt))
      have hZ := compLitW_dummyFig8SmRed (ℓ := ℓ) (Pt := Pt) C Dh encPt encT lam (fig8SmIface ℓ Pt)
      exact compileDynFig8Red_cw_tight (M := 200000) (litCap := 0)
        hWin hℓ hW hPt C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q)
        f8ChalTagLen f8ChalTagLen_pos _ xS
        (redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _))
        (fig8QC_caps_tight hWin hℓ hW hPt C K Dh encPt encT decT lam)
        (f8SessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
          (fig8AnsCap ℓ q n_red))
        (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (fig8SmIface ℓ Pt) f8ChalTagLen)
        (hLit0.trans (by omega)) (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
        (by dsimp only [SessChainBudget.tight36]; decide)

/-! ### §2. Seven Single-Session `M1`-Tier Reductions -/

/-- **#3 `redCKAAuth` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedCKAAuth_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep + 2)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := CkaG Pt)
    (I := ckaTargetIface ℓ Pt) le_rfl hWin hW (hF8.2.2.1 tL htL)
  have hQLBy := @ckaSessQueryCode_opCap_clamp_queryLBy_sharp ℓ w ckaPrngAnsCap Pt _ ⟨0⟩ _ _ _
    (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) C K Dh encPt encT decT lam
  refine compileDynFig8Red_cw_tight (M := 323100000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fun _ => 1100) (fun _ => by decide) _ xS ?_
    (ckaQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam) hQLBy ?_ hLit
    (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)
  · dsimp only [dynFig8RedCKAAuth]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
      exact redOps_dynFig8SingleRed_smallHmac (redOps_compileCkaAtomic_smallHmac _ _ _)
    · simp only [hcl, ↓reduceIte]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_compileCkaAtomic_smallHmac _ _ _)
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
  · dsimp only [dynFig8RedCKAAuth]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · rw [ite_eq_left hcl, v1SessionRedsHaltedRaw_fig8]
      exact (dynFig8SingleRed_compileCkaAtomic_cw_le hℓ _ _ _).trans
        ((Nat.add_le_add_right (redCKAAuthBucketProg_cw_le _ _ _ _ _ _) 3100000).trans (by decide))
    · rw [ite_eq_right hcl]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]
      by_cases hm : tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1)
      · rw [ite_eq_left hm]
        exact (dynFig8SingleRed_compileCkaAtomic_cw_le hℓ _ _ _).trans
          ((Nat.add_le_add_right (redCKAAuthBucketProg_cw_le _ _ _ _ _ _) 3100000).trans
            (by decide))
      · rw [ite_eq_right hm]
        exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (ckaTargetIface ℓ Pt)
          (fun _ => 1100)).trans (by decide)

/-- **#4 `redPRNGAuth` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedPRNGAuth_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
        (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := PrngG Pt)
    (I := prngTargetIface ℓ Pt) le_rfl hWin hW (hF8.2.2.2.1 tL htL t ht)
  refine compileDynFig8Red_cw_tight (M := 633100000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fun _ => 1100) (fun _ => by decide) _ xS ?_
    (prngQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam)
    (prngSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ))
    ?_ hLit (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)
  · dsimp only [dynFig8RedPRNGAuth]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
      exact redOps_dynFig8SingleRed_smallHmac (redOps_compilePrngAtomic_smallHmac _ _ _)
    · simp only [hcl, ↓reduceIte]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_compilePrngAtomic_smallHmac _ _ _)
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
  · dsimp only [dynFig8RedPRNGAuth]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · rw [ite_eq_left hcl, v1SessionRedsHaltedRaw_fig8]
      exact (dynFig8SingleRed_compilePrngAtomic_cw_le hℓ _ _ _).trans
        ((Nat.add_le_add_right (redPRNGAuthBucketHybridProg_cw_le _ _ _ _ _ _ _) 3100000).trans
          (by decide))
    · rw [ite_eq_right hcl]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]
      by_cases hm : tL ∈ admissibleLastLeakGuesses (2 + 1) (q + 4 + 1 + 1) ∧
          t ∈ Finset.Ico (healEpoch tL) (q + 4 + 1 + 2)
      · rw [ite_eq_left hm]
        exact (dynFig8SingleRed_compilePrngAtomic_cw_le hℓ _ _ _).trans
          ((Nat.add_le_add_right (redPRNGAuthBucketHybridProg_cw_le _ _ _ _ _ _ _) 3100000).trans
            (by decide))
      · rw [ite_eq_right hm]
        exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (prngTargetIface ℓ Pt)
          (fun _ => 1100)).trans (by decide)

/-- **#5 `redFSAuth` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedFSAuth_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (hj : j ≤ q)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 (qep + 2))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) xS) := by
  have hq75 := q_add_three_lt_pow75 hWin hW
  have hB0 : (q + 1) * (maxForwardJumps + 1) < 2 ^ 95 := b0_lt_pow95 hq75
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hBnd := hF8.2.2.2.2.1 tL htL t ht j (Nat.lt_succ_of_le hj) stage la
  rw [← dynFig8RedFSAuthExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT
    qep q stage la j tL t] at hBnd
  have hLit := elimDynRed_fig8_litW_le_211M (K := K) (decT := decT) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) le_rfl hWin hW defaultIdKey defaultIdKey hBnd
  have hTriple :
      let R := dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
      let RS := Computational.Proofs.WordRAM.Session.Fig8Compile.fig8ToSessOps K decT R
      Computational.Proofs.WordRAM.Session.TightAdviceCore.liftCompLen
          (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh
            encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ)
            (fsaeadHeaderIface ℓ Pt))
          Computational.Proofs.WordRAM.Session.TightAdviceCore.sessOpLenTight 75
          (Computational.Proofs.WordRAM.Session.TightAdviceSharp.sessBaseTagLenSharp
            (fun _ => 1100)) RS.init +
        Computational.Proofs.WordRAM.Session.TightAdviceCore.liftCompLen
          (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh
            encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ)
            (fsaeadHeaderIface ℓ Pt))
          Computational.Proofs.WordRAM.Session.TightAdviceCore.sessOpLenTight 75
          (Computational.Proofs.WordRAM.Session.TightAdviceSharp.sessBaseTagLenSharp
            (fun _ => 1100)) RS.handle +
        Computational.Proofs.WordRAM.Session.TightAdviceCore.liftCompLen
          (Computational.Proofs.WordRAM.Session.Fig8Compile.withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh
            encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ)
            (fsaeadHeaderIface ℓ Pt))
          Computational.Proofs.WordRAM.Session.TightAdviceCore.sessOpLenTight 75
          (Computational.Proofs.WordRAM.Session.TightAdviceSharp.sessBaseTagLenSharp
            (fun _ => 1100)) RS.finish ≤ 1543530 ∧
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW
          (Computational.Proofs.WordRAM.Session.TightAdviceCore.sessOpWTight ℓ) RS.init +
        Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW
          (Computational.Proofs.WordRAM.Session.TightAdviceCore.sessOpWTight ℓ) RS.handle +
        Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW
          (Computational.Proofs.WordRAM.Session.TightAdviceCore.sessOpWTight ℓ) RS.finish ≤
          3020000 ∧
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps (fun o =>
        Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmallHmacOpB (ℓ := ℓ)
          (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
    dsimp only [dynFig8RedFSAuth, dynFig8RedFSAuthExt]
    by_cases hqep : qep ≤ q + 4
    · rw [ite_eq_left hqep]
      have hqR : qep + 1 < 2 ^ 95 := by omega
      have hT := elimDynRed_compileFsMultiAtomicExt_tight_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
        (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ stage la
        ((q + 1) * (t - healEpoch tL) + j) (qep + 1) (min (2 * q) (q + 2))
        ((q + 1) * (maxForwardJumps + 1)) 450000 200000 927000 2820000 6050 460 1 hqR hB0 _
        (redFSAuthMultiBucketProg_srcBounds (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep + 1)
          maxForwardJumps ((q + 1) * (maxForwardJumps + 1)) (decide (j = 0)) la tL
          (decide (CryptoGames.Party.senderOf t == .A)))
      have hEq : fig8RedFSAuthRawExt (Pt := Pt) ℓ C Dh encPt encT lam (qep + 1) q stage la j tL t =
          Computational.Proofs.WordRAM.Session.DynIdsFsSim.compileFsMultiAtomicExt ℓ Pt C Dh encPt
            encT lam stage la ((q + 1) * (t - healEpoch tL) + j) (qep + 1) (min (2 * q) (q + 2))
            ((q + 1) * (maxForwardJumps + 1)) _ := rfl
      rw [hEq]
      exact ⟨hT.1.trans (by decide), hT.2.1.trans (by decide), hT.2.2⟩
    · rw [ite_eq_right hqep]
      by_cases hcl : tL ∈ admissibleLastLeakGuesses (2 + 1) ((q + 4 + 1) + 1) ∧
          t ∈ Finset.Ico (healEpoch tL) ((q + 4 + 1) + 2)
      · rw [ite_eq_left hcl]
        have hqR : q + 4 + 1 < 2 ^ 95 := by omega
        have hT := elimDynRed_compileFsMultiAtomicExt_tight_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
          (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hℓ stage la
          ((q + 1) * (t - healEpoch tL) + j) (q + 4 + 1) (min (2 * q) (q + 2))
          ((q + 1) * (maxForwardJumps + 1)) 450000 200000 927000 2820000 6050 460 1 hqR hB0 _
          (redFSAuthMultiBucketProg_srcBounds (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1
            (q + 4 + 1) maxForwardJumps ((q + 1) * (maxForwardJumps + 1)) (decide (j = 0)) la tL
            (decide (CryptoGames.Party.senderOf t == .A)))
        have hEq : fig8RedFSAuthRawExt (Pt := Pt) ℓ C Dh encPt encT lam (q + 4 + 1) q stage la j tL t =
            Computational.Proofs.WordRAM.Session.DynIdsFsSim.compileFsMultiAtomicExt ℓ Pt C Dh encPt
              encT lam stage la ((q + 1) * (t - healEpoch tL) + j) (q + 4 + 1) (min (2 * q) (q + 2))
              ((q + 1) * (maxForwardJumps + 1)) _ := rfl
        rw [hEq]
        exact ⟨hT.1.trans (by decide), hT.2.1.trans (by decide), hT.2.2⟩
      · rw [ite_eq_right hcl]
        have hD := elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le (ℓ := ℓ) (Pt := Pt) (C := C)
          (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        exact ⟨hD.1.trans (by decide), by omega, hD.2.2⟩
  exact compileDynFig8Red_tight (Lcap := 1543530) (WopCap := 3020000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q)
    (fun _ => 1100) (fun _ => by decide) _ xS hTriple.2.2
    (fsQC_caps_tight hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (fsSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n_red))
    hTriple.1 hTriple.2.1 hLit
    (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)

/-- **#6 `redCKAPriv` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedCKAPriv_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := CkaG Pt)
    (I := ckaTargetIface ℓ Pt) le_rfl hWin hW (hF8.2.2.2.2.2.1 i hi tL htL)
  have hQLBy := @ckaSessQueryCode_opCap_clamp_queryLBy_sharp ℓ w ckaPrngAnsCap Pt _ ⟨0⟩ _ _ _
    (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) C K Dh encPt encT decT lam
  refine compileDynFig8Red_cw_tight (M := 373100000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fun _ => 1100) (fun _ => by decide) _ xS ?_
    (ckaQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam) hQLBy ?_ hLit
    (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)
  · dsimp only [dynFig8RedCKAPriv]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
      exact redOps_dynFig8SingleRed_smallHmac (redOps_compileCkaAtomic_smallHmac _ _ _)
    · simp only [hcl, ↓reduceIte]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_compileCkaAtomic_smallHmac _ _ _)
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
  · dsimp only [dynFig8RedCKAPriv]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · rw [ite_eq_left hcl, v1SessionRedsHaltedRaw_fig8]
      exact (dynFig8SingleRed_compileCkaAtomic_cw_le hℓ _ _ _).trans
        ((Nat.add_le_add_right (redCKAPrivProg_cw_le _ _ _ _ _ _ _) 3100000).trans (by decide))
    · rw [ite_eq_right hcl]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]
      by_cases hm : i < q + 4 + 1 + 1
      · rw [ite_eq_left hm]
        exact (dynFig8SingleRed_compileCkaAtomic_cw_le hℓ _ _ _).trans
          ((Nat.add_le_add_right (redCKAPrivProg_cw_le _ _ _ _ _ _ _) 3100000).trans (by decide))
      · rw [ite_eq_right hm]
        exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (ckaTargetIface ℓ Pt)
          (fun _ => 1100)).trans (by decide)

/-- **#7 `redCKAPrivU` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedCKAPrivU_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q
        (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := CkaG Pt)
    (I := ckaTargetIface ℓ Pt) le_rfl hWin hW (hF8.2.2.2.2.2.2.1 i hi tL htL)
  have hQLBy := @ckaSessQueryCode_opCap_clamp_queryLBy_sharp ℓ w ckaPrngAnsCap Pt _ ⟨0⟩ _ _ _
    (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) C K Dh encPt encT decT lam
  refine compileDynFig8Red_cw_tight (M := 373100000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
    (ckaQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fun _ => 1100) (fun _ => by decide) _ xS ?_
    (ckaQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam) hQLBy ?_ hLit
    (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)
  · dsimp only [dynFig8RedCKAPrivU]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
      exact redOps_dynFig8SingleRed_smallHmac (redOps_compileCkaAtomic_smallHmac _ _ _)
    · simp only [hcl, ↓reduceIte]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_compileCkaAtomic_smallHmac _ _ _)
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
  · dsimp only [dynFig8RedCKAPrivU]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · rw [ite_eq_left hcl, v1SessionRedsHaltedRaw_fig8]
      exact (dynFig8SingleRed_compileCkaAtomic_cw_le hℓ _ _ _).trans
        ((Nat.add_le_add_right (redCKAPrivUProg_cw_le _ _ _ _ _ _ _) 3100000).trans (by decide))
    · rw [ite_eq_right hcl]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]
      by_cases hm : i < q + 4 + 1 + 1
      · rw [ite_eq_left hm]
        exact (dynFig8SingleRed_compileCkaAtomic_cw_le hℓ _ _ _).trans
          ((Nat.add_le_add_right (redCKAPrivUProg_cw_le _ _ _ _ _ _ _) 3100000).trans (by decide))
      · rw [ite_eq_right hm]
        exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (ckaTargetIface ℓ Pt)
          (fun _ => 1100)).trans (by decide)

/-- **#8 `redPRNGPriv` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedPRNGPriv_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 3 i) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q
        (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0)
        (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := PrngG Pt)
    (I := prngTargetIface ℓ Pt) le_rfl hWin hW (hF8.2.2.2.2.2.2.2.1 i hi tL htL)
  refine compileDynFig8Red_cw_tight (M := 353100000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
    (fun _ => 1100) (fun _ => by decide) _ xS ?_
    (prngQC_caps_tight hWin hℓ hPt C K Dh encPt encT decT lam)
    (prngSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ))
    ?_ hLit (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)
  · dsimp only [dynFig8RedPRNGPriv]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
      exact redOps_dynFig8SingleRed_smallHmac (redOps_compilePrngAtomic_smallHmac _ _ _)
    · simp only [hcl, ↓reduceIte]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_compilePrngAtomic_smallHmac _ _ _)
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
  · dsimp only [dynFig8RedPRNGPriv]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · rw [ite_eq_left hcl, v1SessionRedsHaltedRaw_fig8]
      exact (dynFig8SingleRed_compilePrngAtomic_cw_le hℓ _ _ _).trans
        ((Nat.add_le_add_right (redPRNGPrivProg_cw_le _ _ _ _ _ _ _) 3100000).trans (by decide))
    · rw [ite_eq_right hcl]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]
      by_cases hm : i < q + 4 + 1 + 1
      · rw [ite_eq_left hm]
        exact (dynFig8SingleRed_compilePrngAtomic_cw_le hℓ _ _ _).trans
          ((Nat.add_le_add_right (redPRNGPrivProg_cw_le _ _ _ _ _ _ _) 3100000).trans (by decide))
      · rw [ite_eq_right hm]
        exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (prngTargetIface ℓ Pt)
          (fun _ => 1100)).trans (by decide)

/-- **#9 `redFSPriv` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedFSPriv_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) le_rfl hWin hW (hF8.2.2.2.2.2.2.2.2.1 i hi)
  refine compileDynFig8Red_cw_tight (M := 613100000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q)
    (fun _ => 1100) (fun _ => by decide) _ xS ?_
    (fsQC_caps_tight hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (fsSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n_red))
    ?_ hLit (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)
  · dsimp only [dynFig8RedFSPriv]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
      exact redOps_dynFig8SingleRed_smallHmac (redOps_compileFsAtomic_smallHmac _ _ _)
    · simp only [hcl, ↓reduceIte]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_compileFsAtomic_smallHmac _ _ _)
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
  · dsimp only [dynFig8RedFSPriv]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · rw [ite_eq_left hcl, v1SessionRedsHaltedRaw_fig8]
      exact (dynFig8SingleRed_compileFsAtomic_cw_le hℓ _ _ _).trans
        ((Nat.add_le_add_right (redFSPrivUniProg_cw_le _ _ _ _ _ _) 3100000).trans (by decide))
    · rw [ite_eq_right hcl]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]
      by_cases hm : i < q + 4 + 1 + 1
      · rw [ite_eq_left hm]
        exact (dynFig8SingleRed_compileFsAtomic_cw_le hℓ _ _ _).trans
          ((Nat.add_le_add_right (redFSPrivUniProg_cw_le _ _ _ _ _ _) 3100000).trans (by decide))
      · rw [ite_eq_right hm]
        exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (fsaeadHeaderIface ℓ Pt)
          (fun _ => 1100)).trans (by decide)

/-- **#10 `redFSPrivCoin` tight `M1` cap (`≤ 900M` bits, `≤ 1,560k` instrs)** (valid for all `xS`). -/
theorem dynFig8RedFSPrivCoin_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 2) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    Red1StaticCap SessChainBudget.tight36.tierM1_B SessChainBudget.tight36.tierM1_L
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q
        (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q)
        (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) := by
  have hF8 := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hLit := dynFig8SingleRed_litW_le_211M (K := K) (decT := decT) (W := FsG Pt ℓ)
    (I := fsaeadHeaderIface ℓ Pt) le_rfl hWin hW (hF8.2.2.2.2.2.2.2.2.2.1 i hi)
  refine compileDynFig8Red_cw_tight (M := 613100000) (litCap := 210763776)
    hWin hℓ hW hPt C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q)
    (fun _ => 1100) (fun _ => by decide) _ xS ?_
    (fsQC_caps_tight hWin hℓ hW hPt C K Dh encPt encT decT lam)
    (fsSessQueryCode_opCap_clamp_queryLBy_sharp (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n_red))
    ?_ hLit (by decide) (by dsimp only [SessChainBudget.tight36]; decide)
    (by dsimp only [SessChainBudget.tight36]; decide)
  · dsimp only [dynFig8RedFSPrivCoin]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · simp only [hcl, ↓reduceIte]; rw [v1SessionRedsHaltedRaw_fig8]
      exact redOps_dynFig8SingleRed_smallHmac (redOps_compileFsAtomic_smallHmac _ _ _)
    · simp only [hcl, ↓reduceIte]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]; split_ifs
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_compileFsAtomic_smallHmac _ _ _)
      · exact redOps_dynFig8SingleRed_smallHmac (redOps_dummyFig8SmRed_smallHmac _)
  · dsimp only [dynFig8RedFSPrivCoin]; rw [v1SessionRedsHaltedClamped_eq]
    unfold clampSessionCostedReductionFamily; by_cases hcl : qep ≤ q + 4
    · rw [ite_eq_left hcl, v1SessionRedsHaltedRaw_fig8]
      exact (dynFig8SingleRed_compileFsAtomic_cw_le hℓ _ _ _).trans
        ((Nat.add_le_add_right (redFSPrivUniCoinProg_cw_le _ _ _ _ _ _) 3100000).trans (by decide))
    · rw [ite_eq_right hcl]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      rw [v1SessionRedsHaltedRaw_fig8]
      by_cases hm : i < q + 4 + 1 + 1
      · rw [ite_eq_left hm]
        exact (dynFig8SingleRed_compileFsAtomic_cw_le hℓ _ _ _).trans
          ((Nat.add_le_add_right (redFSPrivUniCoinProg_cw_le _ _ _ _ _ _) 3100000).trans
            (by decide))
      · rw [ite_eq_right hm]
        exact (dynFig8SingleRed_dummyFig8SmRed_cw_le hℓ (fsaeadHeaderIface ℓ Pt)
          (fun _ => 1100)).trans (by decide)

/-! ### §3. Complete `10 / 10` `Fig8RedsStaticCapsAt SessChainBudget.tight36` Bundle -/

/-- **Complete `10 / 10` `Fig8RedsStaticCapsAt SessChainBudget.tight36` for `dynFig8CompiledReds`**
(valid for **all** `xS : ℕ`, with zero extra hypotheses beyond `(hWin, hℓ, hW, hPt)`). -/
theorem dynFig8CompiledReds_tight36
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (xS : ℕ := dynFig8XS ℓ n_red q) :
    Fig8RedsStaticCapsAt SessChainBudget.tight36 qep q
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q xS) where
  challSim := dynFig8ChallSim_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam xS
  privRedB i hi := dynFig8PrivRedB_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  redCKAAuth tL htL :=
    dynFig8RedCKAAuth_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL xS
  redPRNGAuth tL t htL ht :=
    dynFig8RedPRNGAuth_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL t ht xS
  redFSAuth stage la j tL t htL ht hj :=
    dynFig8RedFSAuth_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL htL t ht xS
  redCKAPriv tL i hi htL :=
    dynFig8RedCKAPriv_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redCKAPrivU tL i hi htL :=
    dynFig8RedCKAPrivU_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redPRNGPriv tL i hi htL :=
    dynFig8RedPRNGPriv_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi tL htL xS
  redFSPriv i hi :=
    dynFig8RedFSPriv_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS
  redFSPrivCoin i hi :=
    dynFig8RedFSPrivCoin_tight36 hWin hℓ hW hPt C K Dh encPt encT decT lam i hi xS

/-- Corollary discharging `ptBitsOf Pt ≤ 512` directly from the headline premise
`∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k`. -/
theorem dynFig8CompiledReds_tight36_of_hPtF
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (xS : ℕ := dynFig8XS ℓ n_red q) :
    Fig8RedsStaticCapsAt SessChainBudget.tight36 qep q
      (dynFig8CompiledReds ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q xS) :=
  dynFig8CompiledReds_tight36 hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam xS

end TightFig8Proofs

end Computational.Proofs.WordRAM.Session.TightAdviceFig8
