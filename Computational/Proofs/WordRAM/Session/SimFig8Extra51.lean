/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres  -- proof-setup: allow-public-import HonestSerLeF8 appears in the exported Extra instance
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess and liftSessReC appear in the exported premises
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8Reach appears in the exported premises
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap appears in the exported premises
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap appears in the exported premises
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in the exported premises
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in the exported premises

/-!
# `Extra` instance for `#51` (`dynSimFig8_sessAdv1Spec`): `HonestSerLeF8 ∧ N` (`#22`)

**Not trusted.** Discharges the `HonestSerLeF8` half of `hExtraInit` / `hExtraStep` of
`BankedSessionSpecsS4Sess.dynSimFig8_sessAdv1Spec` from `OuterDFSimHonestSerF8Pres`, for an
arbitrary companion invariant `N` (intended: the `< 2 ^ 60` challenger-nat invariant) whose own
init/step preservation is taken as a premise.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (e2eSessionCodec fig8SmIface)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedInitC
  simFig8HaltedRawStepC simHaltedT)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeF8)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres (simFig8HaltedInitC_honestSerLe
  simFig8HaltedRawStepC_honestSerLe)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap sessOpAnsCap)

namespace Computational.Proofs.WordRAM.Session.SimFig8Extra51

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- The `#51` `Extra` instance: `HonestSerLeF8` together with a companion invariant `N`. -/
@[expose] def f8Extra (N : (simHaltedT ℓ Pt).denote → Prop) (s : (simHaltedT ℓ Pt).denote) : Prop :=
  HonestSerLeF8 s ∧ N s

/-- `hExtraInit` for `f8Extra N` (the `HonestSerLeF8` half is discharged). -/
theorem f8Extra_init
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (N : (simHaltedT ℓ Pt).denote → Prop)
    (hNInit : ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) (.cons () .nil)),
      N v.2) :
    ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) (.cons () .nil)),
      f8Extra N v.2 :=
  fun v hv => ⟨simFig8HaltedInitC_honestSerLe (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    _ _ v hv, hNInit v hv⟩

/-- `hExtraStep` for `f8Extra N` (the `HonestSerLeF8` half is discharged; `N` may use it). -/
theorem f8Extra_step
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (N : (simHaltedT ℓ Pt).denote → Prop)
    (hNStep : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra N s → ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        N v.2) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra N s → ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        f8Extra N v.2 :=
  fun idA idB k s hk hR hEx t ht v hv => ⟨simFig8HaltedRawStepC_honestSerLe
    (pos_of_ramWordWindow hWin) C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q _
    (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) hEx.1 v hv,
    hNStep idA idB k s hk hR hEx t ht v hv⟩

end Computational.Proofs.WordRAM.Session.SimFig8Extra51
