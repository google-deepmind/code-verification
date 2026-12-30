/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simFig8HaltedRawStepC, simHaltedT appear in exported signature
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import sessFig8QPred appears in exported signature
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef  -- proof-setup: allow-public-import F8ChalNatInv appears in exported signature
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap appears in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess, RAMWordWindow appear in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift  -- proof-setup: allow-public-import liftSessReC appears in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8Reach appears in exported signature
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import HonestSerLeF8 appears in exported signature
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap, sessOpAnsCap appear in exported signature
public import Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred  -- proof-setup: allow-public-import sessChalQPred appears in exported signature
public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble

/-!
# `#51` Per-Step `sessFig8QPred` Certificate (`SimFig8QPred51`)

**Not trusted.** Proves `#51`'s `hStepQPred` premise (`sessChalQPred (fig8SmWireBij ℓ Pt)
(sessFig8QPred ℓ n)` across `simFig8HaltedRawStepC`) from `F8Reach`, `HonestSerLeF8`,
`F8ChalNatInv (min qep (q + 4))`, and `Q_sess`, delegating the shared `#51` step/receive
walk to `OuterDFSimQFitAssemble.simFig8HaltedRawStepC_qpred_gen`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessionWireMin)
open CryptoVerification.E2E.RAM (Fig8G SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (e2eSessionCodec fig8SmIface)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedRawStepC simHaltedT)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (sessFig8QPred)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (F8ChalNatInv)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitAssemble (simFig8HaltedRawStepC_qpred_gen)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred (sessChalQPred)

namespace Computational.Proofs.WordRAM.Session.SimFig8QPred51

/-- **`#51` `hStepQPred` Discharger** (`BankedSessionSpecsS4SessSlack`). -/
theorem simFig8HaltedRawStepC_sessChalQPred {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote)
      (t : (SessG ℓ).Domain),
      k < q → F8Reach ℓ q (k + 1) s →
      (HonestSerLeF8 s ∧ F8ChalNatInv (ℓ := ℓ) (Pt := Pt) (min qep (q + 4)) s) →
      Q_sess ℓ n t →
      compQFit (I := reSampI
          (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (sessFig8QPred ℓ n))
        (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
            (min qep (q + 4)) q))
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) := by
  intro idA idB k s t hk hR ⟨hHon, hNat⟩ ht
  have hqep60 : min qep (q + 4) + 2 < 2 ^ 60 := by
    have := Nat.min_le_right qep (q + 4); omega
  have hqepEffFit : Fits w (min qep (q + 4) + 1) :=
    fits_mono (Nat.add_le_add_right (Nat.min_le_left _ _) 1) hqep
  exact simFig8HaltedRawStepC_qpred_gen hWin hLaw hPtF hnMin hℓ hq32 hk hW hqepEffFit
    C K idA idB Dh encPt encT decT lam t ht s hR hHon
    (· < 2 ^ 60) (sessFig8QPred ℓ n)
    (by decide) (fun _ hm => by omega)
    ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right hNat.1.1 1) hqep60,
     Nat.lt_of_le_of_lt (Nat.add_le_add_right hNat.1.2 1) hqep60⟩
    ⟨hNat.2.2.1, hNat.2.2.2.1⟩ hNat.2.2.2.2
    (fun _ h => h)
    (by rintro g₀ (rfl | rfl) ⟨_, _⟩ hlen hnat <;> exact ⟨hlen, trivial, hnat⟩)

end Computational.Proofs.WordRAM.Session.SimFig8QPred51
