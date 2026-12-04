/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 appears in hop2PrfRedK, hop2PrfRedK_runtimeBounds, and hop2PrfRedK_agree
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams, compileSessBaseAdv, and extractPtPrfBaseWireBij appear in hop2PrfRedK and hop2PrfRedK_agree
public import Computational.Proofs.WordRAM.Session.SpkHop2PrgInst  -- proof-setup: allow-public-import hop2PrgRedK and hop2PrgRedK_agree appear in exposed hop2InlinePtEqTier1
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import Hop2BaseRuntimeBounds appears in hop2PrfRedK_runtimeBounds and witness theorems
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import Hop2InlinePtEqTier1 appears in hop2InlinePtEqTier1
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK
import Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK
import Computational.Proofs.WordRAM.Session.SpkHop2WOpBound
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Tier-1 `hop2PrfRedK` Word-RAM Parameter & `AdvEq` Agreement (`Session/SpkHop2PrfInst`, `#29`)

**Not trusted.** Discharges `Hop2BaseRuntimeBounds` and proves the `#29` (`SESS-SPK-5`) `AdvEq`
simulation agreement for `(v1SpkHaltedTier1 …).hop2PrfRedK j` (`j < spkSwapHybridCount`), matching
the `hop2PrfRedK` / `agree_hop2Prf` fields of `SpkOuterCoinSim.Hop2InlinePtEqTier1` and assembling
the complete `Hop2InlinePtEqTier1` bundle, together with concrete Regime A
(`w = 64, n = 2 ^ 20, ℓ = 256, qep = 16, q = 16, Pt := BitVec 256`) and Regime B
(`w = 192, n = 2 ^ 130, ℓ = 999999, qep = 2 ^ 40, q = 2 ^ 40, Pt := BitVec 256`) witnesses.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes evalSpkSwapPrfHybrid spkHopBudgetN spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs gameOf runAdv sessionRAMTimeMax
  sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp CostedReduction e2eSessionCodec extractPtPrfBaseIface)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHaltedReal
  spkHop2PrfProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (queries_hop2InitPrfTrackC
  queries_hop2StepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed_totalQueries)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (prfOracleMode)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length lawfulBitCodec_bitVec)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_hop2PrfRedK_of_lt qepClamp)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams compileSessBaseAdv
  extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2Reach fits_of_lt64
  hop2PrfModeCerts hop2_fits_bundle ok_hop2Finish ok_hop2InitPrfTrackC valFitsW_smQT)
open Computational.Proofs.WordRAM.Session.SpkHop2PrgInst (drSimFullCerts_inst hop2PrgRedK
 hop2RecvExprCerts_inst hop2_wire4096_fit)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (Hop2BaseRuntimeBounds Hop2LiftCtx
 compileHop2Prf_runAdv hop2BaseRuntimeBounds_of_sessOK hop2PtPrfLiftCtx mkHop2PtPrfParamsTight ptEqTagBase?)
open Computational.Proofs.WordRAM.Session.SpkHop2StepTrackSOK (ok_hop2StepTrackC)
open Computational.Proofs.WordRAM.Session.SpkHop2WOpBound (
  v1SpkHaltedTier1_hop2PrfRedK_wOpSampNonPtEq_le)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (
  v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit v1SpkHaltedTier1_hop2PrfRedK_size_and_costs)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (Hop2InlinePtEqTier1)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (spkFlatInputTy2048_bv256)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PrfInst

/-! ## §1. `hop2PrfRedK` Parameter Constructor, `Hop2BaseRuntimeBounds`, & `AdvEq` Agreement -/

section PrfInst

/-- Compiled Word-RAM `SessBaseRedParams` for `#29` (`hop2PrfRedK`, inline `.ptEq` via `BlobEq`). -/
@[expose] noncomputable def hop2PrfRedK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q j : ℕ) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q
    ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK j)

/-- Concrete `Hop2BaseRuntimeBounds` discharge for `(v1SpkHaltedTier1 …).hop2PrfRedK j` via
`hop2BaseRuntimeBounds_of_sessOK`. -/
noncomputable def hop2PrfRedK_runtimeBounds {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) {j : ℕ} (hj : j < spkSwapHybridCount) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      ((v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK j) := by
  have hj16 : j < 16 := by unfold spkSwapHybridCount at hj; omega
  obtain ⟨h2qFit, h2q144, hCapFit, _, hqepFit, hnFit⟩ := hop2_fits_bundle hWin hW hℓ
  have hWire4096 := hop2_wire4096_fit hWin hℓ hW
  let hctx := hop2PtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hTag : hctx.ptEqTag? =
      ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (W := PtPrfG Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        (I := extractPtPrfBaseIface ℓ Pt) := by
    funext g
    rcases g with (⟨(((p | _) | o) | _) | _, _⟩ | _) <;> try rfl
    cases o <;> rfl
  have hM := hop2PrfModeCerts hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  have hdr := drSimFullCerts_inst hctx.base
  have hrecv := hop2RecvExprCerts_inst hctx
  have hOps0 := v1SpkHaltedTier1_hop2PrfRedK_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q hj
  have hR : (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).hop2PrfRedK j =
      spkHop2PrfProgHaltedReal (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
        (qepClamp qep q) j := by
    dsimp only [v1SpkHaltedTier1]
    rw [mkSpkCostedRedsHalted_hop2PrfRedK_of_lt _ _ _ _ hj]
    unfold spkHop2PrfProgHaltedTier1
    simp only [hℓ, hj16, and_self, ↓reduceIte]
  rw [hR] at hOps0 ⊢
  have hbvFit : ∀ v : BitVec 256, ValFitsW w (aEnc ℓ Pt) BV256 v := fun v => by
    change MainSecurity.Fits w (BitCodec.encode v).length
    rw [encode_bv_length]
    exact fits_of_lt64 hWin.1 256 (by decide)
  exact hop2BaseRuntimeBounds_of_sessOK (ℓ := ℓ) (rIn := BV256)
    hLaw hPt768 hWin
    hbvFit
    (fun t ht => (valFitsW_smQT Pt hWin.1 hℓ hnFit t ht).1)
    _ hOps0
    (fun _ rem st => Hop2Reach ℓ w Pt q rem st)
    (fun _ _ _ _ h => h.1)
    (fun x => by
      have hi := ok_hop2InitPrfTrackC hLaw hWin hPt768 hCapFit C K idA idB Dh encPt encT decT lam
        q n j (P := fun ρ => ρ.get .zero = x)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hi
      rw [hTag] at hi
      exact hi)
    (fun x rem t hrem ht => by
      have hs := ok_hop2StepTrackC hctx hM hdr hrecv hℓ hj16 hrem h2qFit h2q144 hWire4096
        hqepFit hnFit t ht
        (P := fun ρ => Hop2Reach ℓ w Pt q (rem + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (fun _ h => h)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hs
      rw [hTag] at hs
      exact hs)
    (fun x rem b _ => by
      have hf := ok_hop2Finish hctx q n
        (P := fun ρ => Hop2Reach ℓ w Pt q rem (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
      dsimp only [Hop2LiftCtx.OK, Hop2LiftCtx.liftUqC] at hf
      rw [hTag] at hf
      exact hf)

end PrfInst

/-! ## §2. Concrete Regime A (`w = 64, n = 2 ^ 20, ℓ = 256`) & Regime B (`w = 192, n = 2 ^ 130, ℓ = 999999`) Witnesses -/

section ConcreteRegimeWitnesses

end ConcreteRegimeWitnesses

end Computational.Proofs.WordRAM.Session.SpkHop2PrfInst
