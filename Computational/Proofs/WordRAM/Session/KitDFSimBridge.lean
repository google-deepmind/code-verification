/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, DFSimPkg.of_sessOK, liftReC, Fig8DFROutBound appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import KitSessTriple and kitLiftC appear in exported theorems

/-!
# `KitSessTriple` → `DFSimPkg` bridge (C8B, SESS-ODF-3)

**Not trusted.** KIT's `SessKitSOK.KitSessTriple` is stated on `KitLiftRe.kitLiftC`, while
`OuterDFDeliverForgeLift.DFSimPkg.of_sessOK` (and C7B's `SrcOK`) use `LiftReC.liftReC`. The two
definitions have identical bodies, so they agree by `rfl` (`kitLiftC_eq_liftReC`).

* `DFSimPkg.of_kitTriple`: a `DFSimPkg` from `RedOps`, `qinVal` and a `KitSessTriple` whose
  output predicate is `Fig8DFRMatch t r ∧ Fig8DFROutBound w n q r`.
* `DFSimPkg.of_kitTripleEx`: the same from `∃ Reach, KitSessTriple …` (the shape returned by
  `kitSessTriple_guardRed` / `kitSessTriple_guardRedStd`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp CostedReduction Iface Ty atomicFig8Ops atomicSig fig8SmCodecDF)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg DFSimPkg.of_sessOK
  Fig8DFROutBound)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)

namespace Computational.Proofs.WordRAM.Session.KitDFSimBridge

section Bridge

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {n q : ℕ}

/-- **`KitSessTriple` → `DFSimPkg`** (with `OutP t r := Fig8DFRMatch t r ∧ Fig8DFROutBound w n q r`). -/
noncomputable def DFSimPkg.of_kitTriple (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    {qFuel xI xS xF : ℕ}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (Reach : ℕ → R₀.σ.denote → Prop)
    (T : KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in
      (fun t r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      qFuel xI xS xF) :
    DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  DFSimPkg.of_sessOK hw64 hw192 hfin qc R₀ hOps₀ Reach hQinVal T.reachVal T.init
    (fun k hk t ht => (T.handle k hk t ht).conseq (fun _ h => h)
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) le_rfl)
    T.fin

/-- **`∃ Reach, KitSessTriple` → `DFSimPkg`**, for the output of `kitSessTriple_guardRed{,Std}`. -/
noncomputable def DFSimPkg.of_kitTripleEx (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    {qFuel xI xS xF : ℕ}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hOps₀ : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (hQinVal : ∀ t, Q_in t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t))
    (hT : ∃ Reach, KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in
      (fun t r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      qFuel xI xS xF) :
    DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀ :=
  DFSimPkg.of_kitTriple hw64 hw192 hfin qc R₀ hOps₀ hQinVal hT.choose hT.choose_spec

end Bridge

end Computational.Proofs.WordRAM.Session.KitDFSimBridge
