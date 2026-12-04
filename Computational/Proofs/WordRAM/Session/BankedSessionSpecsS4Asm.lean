/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec appears in DynOuterDFPhaseSpecs
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8XS appears in DynOuterDFPhaseSpecs
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight appears in DynOuterDFPhaseSpecs
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in DynOuterDFPhaseSpecs
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap  -- proof-setup: allow-public-import sessAllPrimCap appears in DynOuterDFPhaseSpecs
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in DynOuterDFPhaseSpecs
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DF2
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtra
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFs

/-!
# `#53–#59` Outer-`DeliverForge` Bundle (`BankedSessionSpecsS4Asm`)

**Not trusted.** Assembles `DynOuterDFPhaseSpecs` unconditionally (`dynOuterDF_phaseSpecs_closed`)
for all seven outer-`DeliverForge` hops (`#53–#59`) of `dynSessionRAMRedsTight`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.Abstract (ckaAnsBudget prngAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG PtPrfG SessPrimArgs fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessFig8DFAnsCap
  sessFig8DFQPred sessFsAnsCap sessFsQPred sessPhaseTimeK sessPhaseTimeStd sessQueryMaxCka
  sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DF2 (dynB_cka_sessAdv1Spec
  dynB_cka_u_sessAdv1Spec dynB_fs_sessAdv1Spec dynB_fs_u_sessAdv1Spec dynB_prng_sessAdv1Spec
  dynB_prng_u_sessAdv1Spec dynChallSimDF_sessAdv1Spec)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtra (dynBCkaU_tightExtra
  dynBCka_tightExtra dynBPrngU_tightExtra dynBPrng_tightExtra dynChallSimDF_tightExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFTightExtraFs (dynBFsU_tightExtra
  dynBFs_tightExtra)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4Asm

/-- Exact 7-field bundle of `SessAdv1Spec` obligations for the outer-`DeliverForge` hops `#53–#59`
(`challSimDF`, `B_cka`, `B_prng`, `B_fs`, `B_cka_u`, `B_prng_u`, `B_fs_u`) of
`dynSessionRAMRedsTight`. -/
structure DynOuterDFPhaseSpecs (ℓ w n_red qep q : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) : Prop where
  challSimDF :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (Fig8DFG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.challSimDF
      (sessFig8DFQPred ℓ n_red) (sessFig8DFQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1)
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (CkaG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_cka tL t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1)
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
      t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (PrngG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_prng tL t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1)
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (FsG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_fs stage la j tL t)
      (sessFig8DFQPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1)
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (CkaG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_cka_u tL par)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1)
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (PrngG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_prng_u tL par t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1)
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
      j < q →
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (FsG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_fs_u stage la j tL par t)
      (sessFig8DFQPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1)

/-- Unconditional `0`-`hTight` `#53–#59` outer-`DeliverForge` `SessAdv1Spec` closer. -/
theorem dynOuterDF_phaseSpecs_closed {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) :
    DynOuterDFPhaseSpecs ℓ w n_red qep q Pt hWin C K Dh encPt encT decT lam primImpl
      hop2PrgParams hop2PrfParams xSFig8 where
  challSimDF :=
    dynChallSimDF_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam primImpl
      hop2PrgParams hop2PrfParams xSFig8 (dynChallSimDF_tightExtra hWin C K Dh encPt encT decT lam)
  B_cka tL t ht hsh :=
    dynB_cka_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam primImpl
      hop2PrgParams hop2PrfParams xSFig8 tL t ht hsh
      (dynBCka_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam tL t ht hsh)
  B_prng tL t ht hsh :=
    dynB_prng_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam hPrim
      hop2PrgParams hop2PrfParams xSFig8 tL t ht hsh
      (dynBPrng_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam tL t ht hsh)
  B_fs stage la j tL t hj ht hsh :=
    dynB_fs_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam hPrim
      hop2PrgParams hop2PrfParams xSFig8 stage la j tL t hj ht hsh
      (dynBFs_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
        stage la j tL t hj ht hsh)
  B_cka_u tL par htL :=
    dynB_cka_u_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam primImpl
      hop2PrgParams hop2PrfParams xSFig8 tL par htL
      (dynBCkaU_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam tL par htL)
  B_prng_u tL par t htL ht :=
    dynB_prng_u_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam hPrim
      hop2PrgParams hop2PrfParams xSFig8 tL par t htL ht
      (dynBPrngU_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam tL par t htL ht)
  B_fs_u stage la j tL par t htL ht hj :=
    dynB_fs_u_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam hPrim
      hop2PrgParams hop2PrfParams xSFig8 stage la j tL par t htL ht hj
      (dynBFsU_tightExtra hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
        stage la j tL par t htL ht hj)

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4Asm
