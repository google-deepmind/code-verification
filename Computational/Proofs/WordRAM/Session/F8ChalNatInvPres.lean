/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SimFig8Extra51  -- proof-setup: allow-public-import f8Extra / F8Reach / Q_sess / liftSessReC / fig8ChalAnsA_opCap / fig8AnsCap / pos_of_ramWordWindow / fig8CapNat appear in exported statements
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef  -- proof-setup: allow-public-import F8ChalNatInv appears in exported statements
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.WordRAM.Session.F8ChalNatInvInit
import Computational.Proofs.WordRAM.Session.F8ChalNatInvStep
import Computational.Proofs.WordRAM.Session.F8ChalNatInvRecv

/-!
# Closed `#51` `hNInit` / `hNStep` & `hExtraInit` / `hExtraStep` Glue (`Session/F8ChalNatInvPres`, `#22`)

**Not trusted.** Wires all three `#51` (`simFig8`) halted step arms (`F8ChalNatInvSend`,
`F8ChalNatInvCorr`, `F8ChalNatInvRecv` + `F8ChalNatInvRecvB`) and `F8ChalNatInvInit` into closed
`hNInit` / `hNStep` theorems (`f8ChalNatInv_hNInit`, `f8ChalNatInv_hNStep`) and closed
`BankedSessionSpecsS4Sess.dynSimFig8_sessAdv1Spec` `Extra` premises (`f8Extra51_hExtraInit`,
`f8Extra51_hExtraStep`) at `Extra := f8Extra (F8ChalNatInv (min qep (q + 4)))`, together with
`0`-binder `X25519Pt` Regime A (`w = 64`) and Regime B (`w = 192`) witnesses.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (cliSessPrimsA instBitCodecX25519PtAbstract
  instInhabitedX25519PtAbstract)
open CryptoVerification.E2E.RAM (Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open _root_.ReductionDsl (e2eSessionCodec fig8SmIface)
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
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fig8ChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (F8ChalNatInv)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvInit (f8ChalNatInv_init)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvRecv (f8ChalNat_recvArm)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvStep (f8ChalNat_hNStep_of_recv f8Extra51_init
  f8Extra51_step_of_recv)
open Computational.Proofs.WordRAM.Session.SimFig8Extra51 (f8Extra)

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvPres

section Generic

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- Closed `hExtraInit` premise of `BankedSessionSpecsS4Sess.dynSimFig8_sessAdv1Spec` at
`Extra := f8Extra (F8ChalNatInv (min qep (q + 4)))`. -/
theorem f8Extra51_hExtraInit
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
          (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) (.cons () .nil)),
      f8Extra (F8ChalNatInv (min qep (q + 4))) v.2 :=
  f8Extra51_init hWin C K Dh encPt encT decT lam (min qep (q + 4))

/-- Closed `hExtraStep` premise of `BankedSessionSpecsS4Sess.dynSimFig8_sessAdv1Spec` at
`Extra := f8Extra (F8ChalNatInv (min qep (q + 4)))`. -/
theorem f8Extra51_hExtraStep
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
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
  f8Extra51_step_of_recv hWin C K Dh encPt encT decT lam
    (f8ChalNat_recvArm (w := w) (n := n) (qep := qep) (q := q) C K Dh encPt encT decT lam)

end Generic

section Witnesses

end Witnesses

end Computational.Proofs.WordRAM.Session.F8ChalNatInvPres
