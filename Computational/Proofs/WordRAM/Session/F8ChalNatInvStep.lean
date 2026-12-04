/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SimFig8Extra51  -- proof-setup: allow-public-import f8Extra / F8Reach / Q_sess appear in exported premises
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef  -- proof-setup: allow-public-import F8ChalNatBase / F8ChalNatInv appear in exported statements
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvChal  -- proof-setup: allow-public-import F8Qa appears in exported premises
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDispatch  -- proof-setup: allow-public-import dispatch_base_pres is the assembly engine
import Computational.Proofs.WordRAM.Session.F8ChalNatInvInit
import Computational.Proofs.WordRAM.Session.F8ChalNatInvCorr
import Computational.Proofs.WordRAM.Session.F8ChalNatInvSend

/-!
# `#51` `hNStep` assembly for `F8ChalNatInv` (`#22`)

**Not trusted.** Assembles `SimFig8Extra51`'s `hNStep` premise for `N := F8ChalNatInv qE`
(`qE = min qep (q + 4)`) from the three per-arm `SuppCA` preservation facts (send, corrupt,
receive), using H-C's `gsupp → SuppCA` bridge and the generic `dispatch_base_pres`.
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
open _root_.ReductionDsl (Env atomicSessionOps e2eSessionCodec fig8SmIface smQT)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedStepSendC simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (recvHookInpT
  recvHookOfBranchesC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA suppC_of_suppCA)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvChal (F8Qa gsupp_liftSessReC_sub_suppCA_f8)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvCorr (f8ChalNatBase_corr)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDispatch (dispatch_base_pres)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (F8ChalNatBase F8ChalNatInv)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvInit (f8ChalNatInv_init)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvSend (f8ChalNat_sendArm)
open Computational.Proofs.WordRAM.Session.SimFig8Extra51 (f8Extra f8Extra_init f8Extra_step)

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvStep

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- The `#51` receive hook, exactly as bound in `simFig8HaltedRawStepC`. -/
@[expose, reducible] def f8RecvHookC (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :=
  let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
    idA idB qep q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
  recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp

/-- `hNStep` for `f8Extra (F8ChalNatInv (min qep (q + 4)))`, from the three arms. -/
theorem f8ChalNat_hNStep_of_arms
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hSend : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) v,
      SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (F8Qa C K Dh encPt encT decT lam w (fig8AnsCap ℓ q n) fig8CapNat)
        (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB
          (min qep (q + 4)) q)
        (.cons s (.cons qv .nil)) v →
      F8ChalNatBase (min qep (q + 4)) v.2.1.1)
    (hCorr : ∀ (idA idB : IdentityKey) (x : (simFullT ℓ Pt).denote)
      (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) v,
      F8ChalNatBase (min qep (q + 4)) x.1 →
      SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (F8Qa C K Dh encPt encT decT lam w (fig8AnsCap ℓ q n) fig8CapNat)
        (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q)
        (.cons x (.cons qv .nil)) v →
      F8ChalNatBase (min qep (q + 4)) v.2.1)
    (hRecv : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ (x : (recvHookInpT ℓ Pt).denote) v, x.1 = s.1 →
      SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (F8Qa C K Dh encPt encT decT lam w (fig8AnsCap ℓ q n) fig8CapNat)
        (f8RecvHookC (ℓ := ℓ) C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
        (.cons x .nil) v →
      F8ChalNatBase (min qep (q + 4)) v.2.1) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        F8ChalNatInv (min qep (q + 4)) v.2 := by
  intro idA idB k s hk hR hEx t _ v hv
  have hA := gsupp_liftSessReC_sub_suppCA_f8 (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam
    (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat _ _ hv
  have hInv : F8ChalNatBase (min qep (q + 4)) s.1.1 := hEx.2
  exact dispatch_base_pres _ _ q _ _ _ (F8ChalNatBase (min qep (q + 4))) s _
    (hSend idA idB k s hk hR hEx _)
    (hCorr idA idB s.1 _ · hInv)
    (fun x v' hx => hRecv idA idB k s hk hR hEx x v' hx) v hA

/-- Closed `hExtraInit` for `#51` (`dynSimFig8_sessAdv1Spec`) at `Extra := f8Extra (F8ChalNatInv qep_eff)`
(for any `qep_eff`, in particular `min qep (q + 4)`). -/
theorem f8Extra51_init
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep_eff : ℕ) :
    ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) (.cons () .nil)),
      f8Extra (F8ChalNatInv qep_eff) v.2 :=
  f8Extra_init hWin C K Dh encPt encT decT lam (F8ChalNatInv qep_eff)
    (f8ChalNatInv_init hWin C K Dh encPt encT decT lam qep_eff)

/-- `hNStep` for `f8Extra (F8ChalNatInv (min qep (q + 4)))` from the receive arm alone
(discharging the send arm via `F8ChalNatInvSend.f8ChalNat_sendArm` and the corrupt arm via
`F8ChalNatInvCorr.f8ChalNatBase_corr`). -/
theorem f8ChalNat_hNStep_of_recv
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hRecv : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ (x : (recvHookInpT ℓ Pt).denote) v, x.1 = s.1 →
      SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (F8Qa C K Dh encPt encT decT lam w (fig8AnsCap ℓ q n) fig8CapNat)
        (f8RecvHookC (ℓ := ℓ) C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
        (.cons x .nil) v →
      F8ChalNatBase (min qep (q + 4)) v.2.1) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        F8ChalNatInv (min qep (q + 4)) v.2 :=
  f8ChalNat_hNStep_of_arms hWin C K Dh encPt encT decT lam
    (fun idA idB _ s _ _ hEx qv _ hv =>
      f8ChalNat_sendArm C K idA idB Dh encPt encT decT lam w (fig8AnsCap ℓ q n)
        (min qep (q + 4)) q s qv hEx.2 hv)
    (fun idA idB x qv vc hInv hvc =>
      f8ChalNatBase_corr _ idA idB q (min qep (q + 4)) x qv hInv vc
        (suppC_of_suppCA _ _ _ _ hvc))
    hRecv

/-- `hExtraStep` for `#51` (`dynSimFig8_sessAdv1Spec`) at `Extra := f8Extra (F8ChalNatInv (min qep (q + 4)))`
from the receive arm alone. -/
theorem f8Extra51_step_of_recv
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hRecv : ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ (x : (recvHookInpT ℓ Pt).denote) v, x.1 = s.1 →
      SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (F8Qa C K Dh encPt encT decT lam w (fig8AnsCap ℓ q n) fig8CapNat)
        (f8RecvHookC (ℓ := ℓ) C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
        (.cons x .nil) v →
      F8ChalNatBase (min qep (q + 4)) v.2.1) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        f8Extra (F8ChalNatInv (min qep (q + 4))) v.2 :=
  f8Extra_step hWin C K Dh encPt encT decT lam (F8ChalNatInv (min qep (q + 4)))
    (f8ChalNat_hNStep_of_recv hWin C K Dh encPt encT decT lam hRecv)

end Computational.Proofs.WordRAM.Session.F8ChalNatInvStep
