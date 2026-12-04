/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8OKC -- proof-setup: allow-public-import HonestSerLeF8 appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC -- proof-setup: allow-public-import liftSessReC appears in exported signatures

/-!
# `HonestSerLe` preservation for the lifted #51 (`simFig8`) halted init/step (#22)

Untrusted, proofs only. Combines the SuppC bridge `gsupp_liftSessReC_sub_suppC` with the `G`-invariant
engine (`suppC_G`) and the certificates in `OuterDFSimHonestSerF8OKC`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Env smQT fig8SmIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedInitC
  simFig8HaltedRawStepC simHaltedT)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeF8)

open _root_.ReductionDsl (Env)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv (suppC_G GEnv)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8OKC (G_of_noHB' G_simHalted_of H22
  P22 honestF8_of_G pureUntabled_sessTblL simFig8HaltedInitC_okc simFig8HaltedRawStepC_okc)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- #51 init preserves `HonestSerLeF8`. -/
theorem simFig8HaltedInitC_honestSerLe (hw0 : 0 < w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (ρ : Env [.unit]) : ∀ y ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedInitC (ℓ := ℓ) C K Dh encPt encT decT lam)) ρ),
      HonestSerLeF8 y.2 := by
  intro y hy
  have hs := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 A _ ρ hy
  have hρ : GEnv (H22 ℓ Pt) P22 ρ := by
    match ρ with
    | .cons x .nil => exact ⟨G_of_noHB' x (by rfl), trivial⟩
  exact honestF8_of_G (suppC_G _ _ ρ y (simFig8HaltedInitC_okc C K Dh encPt encT decT lam _) hρ hs).2.2

/-- #51 step preserves `HonestSerLeF8`. -/
theorem simFig8HaltedRawStepC_honestSerLe (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (ρ : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) (hρ : HonestSerLeF8 (envHd ρ)) :
    ∀ y ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (simFig8HaltedRawStepC ℓ C K idA idB Dh encPt encT decT lam qep q)) ρ),
      HonestSerLeF8 y.2 := by
  intro y hy
  have hs := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 A _ ρ hy
  have hG : GEnv (H22 ℓ Pt) P22 ρ := by
    match ρ, hρ with
    | .cons s (.cons m .nil), h => exact ⟨G_simHalted_of h, G_of_noHB' m (by rfl), trivial⟩
  exact honestF8_of_G (suppC_G _ _ ρ y (simFig8HaltedRawStepC_okc C K idA idB Dh encPt encT decT lam qep q _
      (pureUntabled_sessTblL (Fig8G Pt ℓ) C K Dh encPt encT decT lam)) hG hs).2.2

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres
