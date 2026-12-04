/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.LocalSessionStepAux  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSm  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.ReductionDsl.IoCapTables
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.SessLay

/-!
# Tight Step Shapes, Two-Way `PrefixReach` Bridge, & Linear `SOKPre` Evaluators (`HaltedPrefixReachSOKDShp`)

Untrusted, proofs only (`Computational/Proofs/`). Module 2 of the `#67` (`COMP-SESS-1`) Track A
`SOKPre` split:

* Tight per-step state shapes (`gsStepShp`, `sessHStepShp`, `mirStepShp`, `stStepShp`,
  `drvStepShp`, `prefixStepShp`) aligned with `HaltedPrefixReachSplit.PrefixReach{1,P,2}` and
  `GhostSnapWFW` (`2 ^ 20` offset).
* Two-way bridge theorems `satG_prefixStepShp_of_reach` and `sat_prefixReachShp_of_satG` connecting
  `PrefixReachShp` + `PrefixStateSem` with `SatG _ prefixStepShp`.
* `PrefixHeadroom`, `satG_qenc_of_qIn`, `valFitsW_qenc_of_qIn`, `valFitsW_prefixStepShp`, reusable
  list/filter `SOKPre` combinators, and linear `aExprLin` / `aCompSessLin` / `aCompCoinLin` rules.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (E2EPureOp e2eOps e2eSig)
open CryptoVerification.E2E.Abstract (sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (AtomicPureOp AtomicSort AtomicSpqrKemOp B BV128 BV256 BV512 Comp
  E2ESessionTag Expr FinT GhostStT IdKey Ops PB PK PU32 PlainT Sig Ty U8 U32 U64 UniformSamplerTag
  atomicPureOps atomicSig bits e2eSessionTargetIface smQT smQenc)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castExpr liftE2EExpr liftSessionComp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps OpHooks Sat Shp le_max_left
  le_max_right le_refl loopShp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB genOpHooks overrideHooks)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre SatG
  aCompE2ECoin aCompE2ESess aExprE2E ansShpSessE2E e2eOpEvalE2E e2ePreOpObl e2ePureHooksG
  e2eTblOpShp envSatG_get ghostJoinShpOk liftE2EOp_dr_eq_aux noGhostSt ofCapTight qFreeE2E
  qFree_liftE2EExpr_aux shp_max_idem smpShpE2E sokG_bind sokG_renameM sokG_ret sokPre_e2eExpr_aux
  sokPre_of_aCompE2ESess sokPre_of_qFree_ret sokPre_qFree_ret sokPre_ret_foldrB_qFree
  sokPre_ret_letE sokPre_ret_pair valFitsW_of_satG)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixStateSem)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (isOuterPureExtra outerPureHooks)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-! ## §1. Tight Per-Step Shapes (`gsStepShp`, `sessHStepShp`, `mirStepShp`, `stStepShp`, `prefixStepShp`) -/

/-- Tight per-sort leaf shape `(wordCap, bitCap)` parameterized by `bitCap` (`2 ^ 20` on `.ghostSt`). -/
@[expose] def wireTightBaseShp (ℓ bitCap : ℕ) : AtomicSort → ℕ × ℕ
  | .pbytes k => ((bitCap / 9) / k.val + 1, bitCap)
  | .bytes k => ((bitCap / 9) / k.val + 1, bitCap)
  | .pu32 | .u32 => (1, 32)
  | .u8 => (1, 8)
  | .u64 => (1, 64)
  | .bv128 => (1, 128)
  | .bv256 => (1, 256)
  | .bv512 => (2, 512)
  | .pk | .idKey => (2, 256)
  | .plain => (ℓ / 32 + 1, 8 * ℓ)
  | .pt => (1, 512)
  | .fin _ => (32, 66)
  | .ghostSt => (2 ^ 20, 2 ^ 25)
  | .binSt => (bitCap, bitCap)

@[expose] def wireTightShp (ℓ natCap listCap bitCap : ℕ) {Pt : Type} :
    (t : Ty (atomicSig ℓ Pt)) → Shp t
  | .base s => wireTightBaseShp ℓ bitCap s
  | .unit => ()
  | .bool => ()
  | .nat => natCap
  | .opt t => wireTightShp ℓ natCap listCap bitCap t
  | .prod t u => (wireTightShp ℓ natCap listCap bitCap t,
      wireTightShp ℓ natCap listCap bitCap u)
  | .sum t u => (wireTightShp ℓ natCap listCap bitCap t,
      wireTightShp ℓ natCap listCap bitCap u)
  | .list t => (listCap, wireTightShp ℓ natCap listCap bitCap t)
  | .tbl t => wireTightShp ℓ natCap listCap bitCap t

/-- Step-indexed shape of `e2eGsTy ℓ` at query counter `u` (`E_u = 4 * u + 4`, `N_u = E_u + 2 ^ 32`). -/
@[expose] def gsStepShp (ℓ u : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ)) :=
  let E := 4 * u + 4
  let N := 4 * u + 4 + 2 ^ 32
  let gShp : Shp (GhostStT (ℓ := ℓ) (Pt := Pt)) := (2 ^ 20 + E, 2 ^ 25)
  let posShp : Shp (liftTy (Pt := Pt) CryptoGames.SM.posTy) := ((), (N, N))
  let recShp : Shp (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.M2Interfaces.e2eRecTy ℓ)) :=
    (posShp, ((ℓ / 32 + 1, 8 * ℓ), (wireTightBaseShp ℓ (18 * ℓ + 2 ^ 25) (.bytes 32), ())))
  ((gShp, gShp),
   ((),
    ((),
     ((N, N),
      ((N, N),
       (N,
        ((2 * u, recShp),
         ((2 * u, posShp),
          ((2 * u, posShp),
           ((N, N),
            ((2 * u, N),
             (2 * u, ((), N)))))))))))))

/-- Step-indexed shape of `sessHTy ℓ Pt` at query counter `u`. -/
@[expose] def sessHStepShp (ℓ u : ℕ) (Pt : Type) :
    Shp (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt) :=
  let N := 2 * u + 2 ^ 32
  let coinsShp : Shp (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemCoinsT ℓ Pt) :=
    ((), ((2, 512), ((2, 512), (1, 256))))
  let sentElShp : Shp (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemSentEntryT ℓ Pt) :=
    (((1, 64), wireTightBaseShp ℓ (18 * ℓ + 2 ^ 21) (.bytes 64)), (1, 32))
  let trShp : Shp (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.kemTrackT ℓ Pt) :=
    ((1, 64),
     (coinsShp,
      (((7737, 2 ^ 21), (7737, 2 ^ 21)),
       ((2 * u, sentElShp),
        ((N, N),
         ((2, 512), (1, 256)))))))
  (trShp, (2 * u, ((2 * ℓ + 130000, 9 * (2 * ℓ + 130000) + 1), ())))

@[expose] def mirSendElShp (S : Setup) (ℓ nIO : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)) :=
  (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
   (wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
      (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.bundleT),
    wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)))

@[expose] def mirStepShp (S : Setup) (ℓ nIO u : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBaseTy S ℓ)) :=
  (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
     (liftTy (ℓ := ℓ) (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorPrinEntryTy S))),
   (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
      (liftTy (ℓ := ℓ) (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorBundleEntryTy S))),
    (wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
       (liftTy (ℓ := ℓ) (Pt := Pt) (.list (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorOpkEntryTy S))),
     (2 * u, mirSendElShp S ℓ nIO Pt))))

@[expose] def prinEntryStepShp (ℓ nIO : ℕ) (Pt : Type) :
    Shp (liftTy (ℓ := ℓ) (Pt := Pt) Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy) :=
  (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32),
   (wireTightBaseShp ℓ (2 ^ 17) (.pbytes 32),
    (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32),
     (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32),
      ()))))

@[expose] def initEntryStepShp (S : Setup) (ℓ nIO : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy ℓ S)) :=
  wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
    (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eInitiatorEntryTy ℓ S))

@[expose] def respEntryStepShp (S : Setup) (ℓ nIO : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S)) :=
  wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
    (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eRespEntryTy ℓ S))

@[expose] def stStepShp (S : Setup) (ℓ nIO u : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eKeyIndStateTy ℓ S)) :=
  ((),
   ((4 * u, (2 ^ 32, prinEntryStepShp ℓ nIO Pt)),
    ((4 * u,
       ((2 ^ 32, 2 ^ 32),
        wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
          (liftTy (ℓ := ℓ) (Pt := Pt) Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy))),
     ((4 * u,
        ((2 ^ 32, (2 ^ 32, 2 ^ 32)),
         wireTightShp ℓ (2 ^ 32) 0 (9 * nIO + 2 ^ 17)
           (liftTy (ℓ := ℓ) (Pt := Pt) Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eOpkEntryTy))),
      ((4 * u, initEntryStepShp S ℓ nIO Pt),
       ((4 * u, respEntryStepShp S ℓ nIO Pt),
        ((4 * u, (2 ^ 32, (2 ^ 32, 2 ^ 32))),
         ((4 * u, (2 ^ 32, (2 ^ 32, 2 ^ 32))),
          (wireTightShp ℓ (2 ^ 32) (4 * u) (9 * nIO + 2 ^ 17)
             (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod .nat (.prod CryptoVerification.E2E.Costed.PU32
               (.prod CryptoVerification.E2E.Costed.PU32
                 (CryptoVerification.E2E.Costed.PB 32)))))),
           (wireTightShp ℓ (2 ^ 32) (4 * u) (9 * nIO + 2 ^ 17)
              (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.PB 192)
                CryptoVerification.E2E.Costed.drKeyT))),
            (4 * u,
             (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32),
              wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) (.pbytes 32)))))))))))))

@[expose] def instElStepShp (S : Setup) (ℓ u : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)) :=
  (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)),
   (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT),
    ((2, 256), ((2, 256), ((1, 256), gsStepShp ℓ u Pt)))))

@[expose] def drvStepShp (S : Setup) (ℓ : ℕ) (Pt : Type) (qStart nIO u : ℕ) :
    Shp (drvTy S ℓ Pt) :=
  let corrShp := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))
  let revShp := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
  let consShp := wireTightShp ℓ (2 ^ 32) (2 * u) (2 ^ 17)
    (liftTy (ℓ := ℓ) (Pt := Pt) (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_recv)
        (CryptoVerification.E2E.Costed.FinT S.N_opk)))))
  let metaElShp := wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
    (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy S ℓ))
  (mirStepShp S ℓ nIO u Pt,
   (corrShp,
    ((revShp, consShp),
     ((min (qStart + 1) u, instElStepShp S ℓ u Pt),
      ((min (qStart + 1) u, metaElShp),
       (stStepShp S ℓ nIO u Pt, ((), ())))))))

/-- Step-indexed shape of `Rp.σ = .prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))` at step `u`. -/
@[expose] def prefixStepShp (S : Setup) (ℓ : ℕ) (Pt : Type) (qStart nIO u : ℕ) :
    Shp (.prod (drvTy S ℓ Pt)
      (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt))) :=
  (drvStepShp S ℓ Pt qStart nIO u, (min (qStart + 1) u, sessHStepShp ℓ u Pt))

/-- Shape of `keyIndRT` returned by PQXDH branches: `2 ^ 17` on mirror-stored arms (`initPrinResp`,
`pkResp`, `bundleResp`, `hdrResp`, and the `hdrT` half of `initUnfreshResp`) and `9 * nIO + 2 ^ 17`
on secret/key arms (`corrResp`, `drKeyT` half of `initUnfreshResp`, `drKeyResp`, `dhSecretsResp`,
`spkSkResp`). -/
@[expose] def kiRespShp (ℓ nIO : ℕ) (Pt : Type) :
    Shp (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ))) :=
  let bSmall := 2 ^ 17
  let bBig := 9 * nIO + 2 ^ 17
  let pbSmall := wireTightBaseShp ℓ bSmall (.pbytes 32)
  let pbBig := wireTightBaseShp ℓ bBig (.pbytes 32)
  let bndSmall := wireTightShp ℓ (2 ^ 32) 0 bSmall
    (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.bundleT)
  let hdrSmall := wireTightShp ℓ (2 ^ 32) 0 bSmall
    (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.hdrT)
  let dkBig := wireTightShp ℓ (2 ^ 32) 0 bBig
    (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.drKeyT)
  let dhSecBig := wireTightShp ℓ (2 ^ 32) 0 bBig
    (liftTy (ℓ := ℓ) (Pt := Pt) CryptoVerification.E2E.Costed.dhSecretsT)
  ((),
   ((pbSmall, pbSmall),
    (pbSmall,
     ((pbBig, pbBig),
      (bndSmall,
       (hdrSmall,
        ((dkBig, hdrSmall),
         ((),
          (dkBig,
           (dhSecBig, pbBig))))))))))

@[expose] def shpFitsUniform {ℓ : ℕ} {Pt : Type}
    (natCap listCap wordCap bitCap : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop
  | .base .ghostSt, s =>
      (show ℕ × ℕ from s).2 ≤ 2 ^ 25 ∧ (show ℕ × ℕ from s).1 - 2 ^ 20 ≤ 2 ^ 191
  | .base _, s => (show ℕ × ℕ from s).1 ≤ wordCap ∧ (show ℕ × ℕ from s).2 ≤ bitCap
  | .unit, _ | .bool, _ => True
  | .nat, s => (show ℕ from s) ≤ natCap
  | .opt t, s | .tbl t, s => shpFitsUniform natCap listCap wordCap bitCap t s
  | .prod t u, s | .sum t u, s =>
      shpFitsUniform natCap listCap wordCap bitCap t s.1 ∧
        shpFitsUniform natCap listCap wordCap bitCap u s.2
  | .list t, s =>
      (show ℕ from s.1) ≤ listCap ∧ shpFitsUniform natCap listCap wordCap bitCap t s.2

theorem qTot_lt_pow_w_sub_32 (S : Setup) (ℓ qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    128 * (b.q_total + qStart + (∑ k ∈ Finset.range qStart, qs k) + 2) < 2 ^ (w - 32) := by
  obtain ⟨hw64, _⟩ := hWin
  set nIO := sessionIOBound ℓ qep n
  set qDR := ∑ k ∈ Finset.range qStart, qs k
  set qTot := b.q_total + qStart + qDR
  have hnIO : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO, sessionIOBound, sessionGameAnsBound,
      CryptoVerification.E2E.Abstract.sessionAnsSlack]
    omega
  have hTime : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    show 1024 * ((qTot + 1) * (nIO + 1)) ≤
      65536 * CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR ((Finset.range qStart).sup qs) qep ℓ +
        1024 * ((qTot + 1) * (nIO + 1)) + 1024
    omega
  have hMul1 : 2 ^ 28 * (qTot + 1) ≤ (qTot + 1) * (nIO + 1) := by
    calc 2 ^ 28 * (qTot + 1) = (qTot + 1) * 2 ^ 28 := Nat.mul_comm _ _
      _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_left _ (by omega)
  have hMul2 : 2 ^ 38 * (qTot + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    have h1024 : (2 : ℕ) ^ 38 * (qTot + 1) = 1024 * (2 ^ 28 * (qTot + 1)) := by
      rw [show (2 : ℕ) ^ 38 = 1024 * 2 ^ 28 by decide, Nat.mul_assoc]
    rw [h1024]
    exact le_trans (Nat.mul_le_mul_left 1024 hMul1) hTime
  have hL : 2 * (2 ^ 38 * (qTot + 1)) ≤
      2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) +
        nIO + 1 :=
    le_trans (le_trans (Nat.mul_le_mul_left 2
      (le_trans hMul2 (Nat.le_add_right _ (modelRAMTimeByKind S ℓ qep b qStart qs nIO))))
      (Nat.le_add_right _ nIO)) (Nat.le_add_right _ 1)
  have hR : 2 ≤ w + 1 := by omega
  have hW_lt : (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).1 (by unfold RAMWidthOK at hW; omega)
  have hq2 : qTot + 2 ≤ 2 * (qTot + 1) := by omega
  have h39_eq : (2 : ℕ) ^ 39 * (2 * (qTot + 1)) = 2 * (2 ^ 38 * (qTot + 1)) * 2 := by
    have hp : (2 : ℕ) ^ 39 = 2 * 2 ^ 38 := by decide
    rw [hp, Nat.mul_assoc, Nat.mul_left_comm (2 ^ 38) 2 (qTot + 1)]
    exact Nat.mul_comm 2 (2 * (2 ^ 38 * (qTot + 1)))
  have hMul3 : 2 ^ 39 * (qTot + 2) < 2 ^ w := by
    calc 2 ^ 39 * (qTot + 2)
        ≤ 2 ^ 39 * (2 * (qTot + 1)) := Nat.mul_le_mul_left _ hq2
      _ = 2 * (2 ^ 38 * (qTot + 1)) * 2 := h39_eq
      _ ≤ (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
            modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) :=
          Nat.mul_le_mul hL hR
      _ < 2 ^ w := hW_lt
  have hPow : (2 : ℕ) ^ w = 2 ^ 32 * 2 ^ (w - 32) := by
    rw [← Nat.pow_add, show 32 + (w - 32) = w by omega]
  rw [hPow] at hMul3
  have h39 : 2 ^ 39 * (qTot + 2) = 2 ^ 32 * (128 * (qTot + 2)) := by
    rw [show (2 : ℕ) ^ 39 = 2 ^ 32 * 128 by decide, Nat.mul_assoc]
  rw [h39] at hMul3
  exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide))).1 hMul3

theorem shpFitsUniform_wireTightBaseShp {ℓ bitCap nC lC wC bC : ℕ} {Pt : Type}
    (hw25 : 2 ^ 25 ≤ wC) (hb25 : 2 ^ 25 ≤ bC)
    (hℓw : 8 * ℓ + 1 ≤ wC) (hℓb : 8 * ℓ ≤ bC)
    (hbw : bitCap ≤ wC) (hbw1 : bitCap / 9 + 1 ≤ wC) (hbb : bitCap ≤ bC) :
    ∀ bs : AtomicSort, bs ≠ .ghostSt →
      shpFitsUniform (ℓ := ℓ) (Pt := Pt) nC lC wC bC (.base bs) (wireTightBaseShp ℓ bitCap bs)
  | .pbytes k, _ | .bytes k, _ => by
      dsimp only [wireTightBaseShp, shpFitsUniform]
      have hd : (bitCap / 9) / k.val ≤ bitCap / 9 := Nat.div_le_self _ _
      exact ⟨by omega, hbb⟩
  | .pu32, _ | .u32, _ | .u8, _ | .u64, _ | .bv128, _ | .bv256, _ | .bv512, _
  | .pk, _ | .idKey, _ | .pt, _ | .fin _, _ => by
      dsimp only [wireTightBaseShp, shpFitsUniform]; exact ⟨by omega, by omega⟩
  | .plain, _ => by
      dsimp only [wireTightBaseShp, shpFitsUniform]; exact ⟨by omega, hℓb⟩
  | .ghostSt, h => False.elim (h rfl)
  | .binSt, _ => ⟨hbw, hbb⟩

theorem shpFitsUniform_wireTightShp {ℓ n₁ l₁ b₁ n₂ l₂ w₂ b₂ : ℕ} {Pt : Type}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂)
    (hw25 : 2 ^ 25 ≤ w₂) (hb25 : 2 ^ 25 ≤ b₂)
    (hℓw : 8 * ℓ + 1 ≤ w₂) (hℓb : 8 * ℓ ≤ b₂)
    (hbw : b₁ ≤ w₂) (hbw1 : b₁ / 9 + 1 ≤ w₂) (hbb : b₁ ≤ b₂) :
    ∀ t : Ty (atomicSig ℓ Pt),
      noGhostSt t = true →
      shpFitsUniform n₂ l₂ w₂ b₂ t (wireTightShp ℓ n₁ l₁ b₁ t)
  | .base .ghostSt, h => Bool.noConfusion h
  | .base bs, h =>
      shpFitsUniform_wireTightBaseShp hw25 hb25 hℓw hℓb hbw hbw1 hbb bs
        (by intro heq; subst heq; exact Bool.noConfusion h)
  | .unit, _ | .bool, _ => trivial
  | .nat, _ => hn
  | .opt t, h | .tbl t, h =>
      shpFitsUniform_wireTightShp hn hl hw25 hb25 hℓw hℓb hbw hbw1 hbb t h
  | .prod t u, h | .sum t u, h =>
      ⟨shpFitsUniform_wireTightShp hn hl hw25 hb25 hℓw hℓb hbw hbw1 hbb t
         (Bool.and_eq_true_iff.1 h).1,
       shpFitsUniform_wireTightShp hn hl hw25 hb25 hℓw hℓb hbw hbw1 hbb u
         (Bool.and_eq_true_iff.1 h).2⟩
  | .list t, h =>
      ⟨hl, shpFitsUniform_wireTightShp hn hl hw25 hb25 hℓw hℓb hbw hbw1 hbb t h⟩

theorem shpFitsUniform_prefixStepShp (S : Setup) (ℓ qep n qStart qTot u : ℕ) (Pt : Type)
    (hu : u ≤ 2 * qTot + 2) (hq191 : 8 * qTot + 12 ≤ 2 ^ 191) :
    let nIO := sessionIOBound ℓ qep n
    shpFitsUniform
      (4 * (2 * qTot + 2) + 4 + 2 ^ 32)
      (max (qStart + 1) (8 * qTot + 8))
      (max (18 * ℓ + 2 ^ 25) (9 * nIO + 2 ^ 17))
      (max (18 * ℓ + 2 ^ 25) (9 * nIO + 2 ^ 17))
      (.prod (drvTy S ℓ Pt)
        (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt)))
      (prefixStepShp S ℓ Pt qStart nIO u) := by
  intro nIO
  have hnIO : 18 * ℓ + 2 ^ 28 + 2 ^ 23 ≤ nIO := by
    dsimp only [nIO, sessionIOBound, sessionGameAnsBound,
      CryptoVerification.E2E.Abstract.sessionAnsSlack]
    omega
  set nC := 4 * (2 * qTot + 2) + 4 + 2 ^ 32
  set lC := max (qStart + 1) (8 * qTot + 8)
  set wC := max (18 * ℓ + 2 ^ 25) (9 * nIO + 2 ^ 17)
  set bC := max (18 * ℓ + 2 ^ 25) (9 * nIO + 2 ^ 17)
  have hn32 : 2 ^ 32 ≤ nC := by omega
  have hnN : 4 * u + 4 + 2 ^ 32 ≤ nC := by omega
  have hn2u32 : 2 * u + 2 ^ 32 ≤ nC := by omega
  have hl2u : 2 * u ≤ lC := (by omega : 2 * u ≤ 8 * qTot + 8).trans (Nat.le_max_right _ _)
  have hl4u : 4 * u ≤ lC := (by omega : 4 * u ≤ 8 * qTot + 8).trans (Nat.le_max_right _ _)
  have hlmin : min (qStart + 1) u ≤ lC :=
    (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  have hwBig : 9 * nIO + 2 ^ 17 ≤ wC := Nat.le_max_right _ _
  have hbBig : 9 * nIO + 2 ^ 17 ≤ bC := Nat.le_max_right _ _
  have hw25 : 2 ^ 25 ≤ wC := (by omega : 2 ^ 25 ≤ 18 * ℓ + 2 ^ 25).trans (Nat.le_max_left _ _)
  have hb25 : 2 ^ 25 ≤ bC := (by omega : 2 ^ 25 ≤ 18 * ℓ + 2 ^ 25).trans (Nat.le_max_left _ _)
  have hℓw : 8 * ℓ + 1 ≤ wC := (by omega : 8 * ℓ + 1 ≤ 9 * nIO + 2 ^ 17).trans hwBig
  have hℓb : 8 * ℓ ≤ bC := (by omega : 8 * ℓ ≤ 9 * nIO + 2 ^ 17).trans hbBig
  have hT : ∀ (t : Ty (atomicSig ℓ Pt)) (l₀ b₀ : ℕ),
      l₀ ≤ lC → b₀ ≤ wC → b₀ / 9 + 1 ≤ wC → b₀ ≤ bC → noGhostSt t = true →
      shpFitsUniform nC lC wC bC t (wireTightShp ℓ (2 ^ 32) l₀ b₀ t) :=
    fun t _ _ hl₀ hbw hbw1 hbb hng =>
      shpFitsUniform_wireTightShp hn32 hl₀ hw25 hb25 hℓw hℓb hbw hbw1 hbb t hng
  have h17w : 2 ^ 17 ≤ wC := (by decide : 2 ^ 17 ≤ 2 ^ 25).trans hw25
  have h17w1 : (2 ^ 17) / 9 + 1 ≤ wC := (by decide : (2 ^ 17) / 9 + 1 ≤ 2 ^ 25).trans hw25
  have h17b : 2 ^ 17 ≤ bC := (by decide : 2 ^ 17 ≤ 2 ^ 25).trans hb25
  have hBigW1 : (9 * nIO + 2 ^ 17) / 9 + 1 ≤ wC :=
    (by omega : (9 * nIO + 2 ^ 17) / 9 + 1 ≤ 9 * nIO + 2 ^ 17).trans hwBig
  have hB17 : ∀ bs : AtomicSort, bs ≠ .ghostSt →
      shpFitsUniform (ℓ := ℓ) (Pt := Pt) nC lC wC bC (.base bs) (wireTightBaseShp ℓ (2 ^ 17) bs) :=
    shpFitsUniform_wireTightBaseShp hw25 hb25 hℓw hℓb h17w h17w1 h17b
  have hBBig : ∀ bs : AtomicSort, bs ≠ .ghostSt →
      shpFitsUniform (ℓ := ℓ) (Pt := Pt) nC lC wC bC (.base bs)
        (wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) bs) :=
    shpFitsUniform_wireTightBaseShp hw25 hb25 hℓw hℓb hwBig hBigW1 hbBig
  have hSt : shpFitsUniform nC lC wC bC _ (stStepShp S ℓ nIO u Pt) := by
    dsimp only [stStepShp, prinEntryStepShp, initEntryStepShp, respEntryStepShp]
    refine ⟨trivial,
      ⟨⟨hl4u, ⟨hn32, ⟨hBBig _ (by decide), ⟨hB17 _ (by decide),
        ⟨hBBig _ (by decide), ⟨hBBig _ (by decide), trivial⟩⟩⟩⟩⟩⟩,
       ⟨⟨hl4u, ⟨⟨hn32, hn32⟩, hT _ _ _ (Nat.zero_le _) hwBig hBigW1 hbBig rfl⟩⟩,
        ⟨⟨hl4u, ⟨⟨hn32, ⟨hn32, hn32⟩⟩, hT _ _ _ (Nat.zero_le _) hwBig hBigW1 hbBig rfl⟩⟩,
         ⟨⟨hl4u, hT _ _ _ (Nat.zero_le _) hwBig hBigW1 hbBig rfl⟩,
          ⟨⟨hl4u, hT _ _ _ (Nat.zero_le _) hwBig hBigW1 hbBig rfl⟩,
           ⟨⟨hl4u, ⟨hn32, ⟨hn32, hn32⟩⟩⟩,
            ⟨⟨hl4u, ⟨hn32, ⟨hn32, hn32⟩⟩⟩,
             ⟨hT _ _ _ hl4u hwBig hBigW1 hbBig rfl,
              ⟨hT _ _ _ hl4u hwBig hBigW1 hbBig rfl,
               ⟨hl4u, ⟨hBBig _ (by decide), hBBig _ (by decide)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  dsimp only [prefixStepShp, drvStepShp, mirStepShp, mirSendElShp, instElStepShp]
  refine ⟨⟨⟨hT _ _ _ hl2u h17w h17w1 h17b rfl,
     ⟨hT _ _ _ hl2u h17w h17w1 h17b rfl,
      ⟨hT _ _ _ hl2u h17w h17w1 h17b rfl,
       ⟨hl2u, ⟨hT _ _ _ (Nat.zero_le _) h17w h17w1 h17b rfl,
         ⟨hT _ _ _ (Nat.zero_le _) hwBig hBigW1 hbBig rfl,
          hT _ _ _ (Nat.zero_le _) h17w h17w1 h17b rfl⟩⟩⟩⟩⟩⟩,
    ⟨hT _ _ _ hl2u h17w h17w1 h17b rfl,
     ⟨⟨hT _ _ _ hl2u h17w h17w1 h17b rfl, hT _ _ _ hl2u h17w h17w1 h17b rfl⟩,
      ⟨⟨hlmin, ⟨hT _ _ _ (Nat.zero_le _) h17w h17w1 h17b rfl,
        ⟨hT _ _ _ (Nat.zero_le _) h17w h17w1 h17b rfl,
         ⟨⟨(by decide : 2 ≤ 2 ^ 25).trans hw25, (by decide : 256 ≤ 2 ^ 25).trans hb25⟩,
          ⟨⟨(by decide : 2 ≤ 2 ^ 25).trans hw25, (by decide : 256 ≤ 2 ^ 25).trans hb25⟩,
           ⟨⟨(by decide : 1 ≤ 2 ^ 25).trans hw25, (by decide : 256 ≤ 2 ^ 25).trans hb25⟩,
            ?_⟩⟩⟩⟩⟩⟩,
       ⟨⟨hlmin, hT _ _ _ (Nat.zero_le _) h17w h17w1 h17b rfl⟩,
        ⟨hSt, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩,
    ⟨hlmin, ?_⟩⟩
  · have hRecB : shpFitsUniform (ℓ := ℓ) (Pt := Pt) nC lC wC bC (.base (.bytes 32))
        (wireTightBaseShp ℓ (18 * ℓ + 2 ^ 25) (.bytes 32)) :=
      shpFitsUniform_wireTightBaseShp hw25 hb25 hℓw hℓb
        (Nat.le_max_left _ _)
        ((by omega : (18 * ℓ + 2 ^ 25) / 9 + 1 ≤ 18 * ℓ + 2 ^ 25).trans (Nat.le_max_left _ _))
        (Nat.le_max_left _ _) (.bytes 32) (by decide)
    dsimp only [gsStepShp, shpFitsUniform]
    refine ⟨⟨⟨le_rfl, by omega⟩, ⟨le_rfl, by omega⟩⟩,
      ⟨trivial, ⟨trivial, ⟨⟨hnN, hnN⟩, ⟨⟨hnN, hnN⟩, ⟨hnN,
        ⟨⟨hl2u, ⟨⟨trivial, ⟨hnN, hnN⟩⟩, ⟨⟨by omega, by omega⟩, ⟨hRecB, trivial⟩⟩⟩⟩,
         ⟨⟨hl2u, ⟨trivial, ⟨hnN, hnN⟩⟩⟩,
          ⟨⟨hl2u, ⟨trivial, ⟨hnN, hnN⟩⟩⟩,
           ⟨⟨hnN, hnN⟩,
            ⟨⟨hl2u, hnN⟩,
             ⟨hl2u, ⟨trivial, hnN⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · have hSentB : shpFitsUniform (ℓ := ℓ) (Pt := Pt) nC lC wC bC (.base (.bytes 64))
        (wireTightBaseShp ℓ (18 * ℓ + 2 ^ 21) (.bytes 64)) :=
      shpFitsUniform_wireTightBaseShp hw25 hb25 hℓw hℓb
        ((by omega : 18 * ℓ + 2 ^ 21 ≤ 18 * ℓ + 2 ^ 25).trans (Nat.le_max_left _ _))
        ((by omega : (18 * ℓ + 2 ^ 21) / 9 + 1 ≤ 18 * ℓ + 2 ^ 25).trans (Nat.le_max_left _ _))
        ((by omega : 18 * ℓ + 2 ^ 21 ≤ 18 * ℓ + 2 ^ 25).trans (Nat.le_max_left _ _))
        (.bytes 64) (by decide)
    have hwHW : 2 * ℓ + 130000 ≤ wC :=
      (Nat.add_le_add (Nat.mul_le_mul_right ℓ (by decide : 2 ≤ 18))
        (by decide : 130000 ≤ 2 ^ 25)).trans (Nat.le_max_left _ _)
    have hbHW : 9 * (2 * ℓ + 130000) + 1 ≤ bC := by
      have hdist : 9 * (2 * ℓ + 130000) + 1 = (9 * 2) * ℓ + (9 * 130000 + 1) := by
        rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
      rw [hdist]
      exact (Nat.add_le_add (Nat.mul_le_mul_right ℓ (by decide : 9 * 2 ≤ 18))
        (by decide : 9 * 130000 + 1 ≤ 2 ^ 25)).trans (Nat.le_max_left _ _)
    have h1w : 1 ≤ wC := (by decide : 1 ≤ 2 ^ 25).trans hw25
    have h2w : 2 ≤ wC := (by decide : 2 ≤ 2 ^ 25).trans hw25
    have h7737w : 7737 ≤ wC := (by decide : 7737 ≤ 2 ^ 25).trans hw25
    have h32b : 32 ≤ bC := (by decide : 32 ≤ 2 ^ 25).trans hb25
    have h64b : 64 ≤ bC := (by decide : 64 ≤ 2 ^ 25).trans hb25
    have h256b : 256 ≤ bC := (by decide : 256 ≤ 2 ^ 25).trans hb25
    have h512b : 512 ≤ bC := (by decide : 512 ≤ 2 ^ 25).trans hb25
    have h21b : 2 ^ 21 ≤ bC := (by decide : 2 ^ 21 ≤ 2 ^ 25).trans hb25
    dsimp only [sessHStepShp, shpFitsUniform]
    refine ⟨⟨⟨h1w, h64b⟩,
      ⟨⟨trivial, ⟨⟨h2w, h512b⟩, ⟨⟨h2w, h512b⟩, ⟨h1w, h256b⟩⟩⟩⟩,
       ⟨⟨⟨h7737w, h21b⟩, ⟨h7737w, h21b⟩⟩,
        ⟨⟨hl2u, ⟨⟨⟨h1w, h64b⟩, hSentB⟩, ⟨h1w, h32b⟩⟩⟩,
         ⟨⟨hn2u32, hn2u32⟩,
          ⟨⟨h2w, h512b⟩, ⟨h1w, h256b⟩⟩⟩⟩⟩⟩⟩,
      ⟨hl2u, ⟨⟨hwHW, hbHW⟩, trivial⟩⟩⟩

theorem wireTightBaseShp_mono {ℓ b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    ∀ bs : AtomicSort,
      (wireTightBaseShp ℓ b₁ bs).1 ≤ (wireTightBaseShp ℓ b₂ bs).1 ∧
        (wireTightBaseShp ℓ b₁ bs).2 ≤ (wireTightBaseShp ℓ b₂ bs).2
  | .pbytes _ | .bytes _ =>
      ⟨Nat.add_le_add_right (Nat.div_le_div_right (Nat.div_le_div_right hb)) 1, hb⟩
  | .binSt => ⟨hb, hb⟩
  | .pu32 | .u32 | .u8 | .u64 | .bv128 | .bv256 | .bv512 | .pk | .idKey
  | .plain | .pt | .fin _ | .ghostSt => ⟨le_rfl, le_rfl⟩

theorem wireTightShp_mono {ℓ n₁ l₁ b₁ n₂ l₂ b₂ : ℕ} {Pt : Type}
    (hn : n₁ ≤ n₂) (hl : l₁ ≤ l₂) (hb : b₁ ≤ b₂) :
    ∀ t : Ty (atomicSig ℓ Pt),
      Shp.Le t (wireTightShp ℓ n₁ l₁ b₁ t) (wireTightShp ℓ n₂ l₂ b₂ t)
  | .base bs => wireTightBaseShp_mono hb bs
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => wireTightShp_mono hn hl hb t
  | .prod t u | .sum t u => ⟨wireTightShp_mono hn hl hb t, wireTightShp_mono hn hl hb u⟩
  | .list t => ⟨hl, wireTightShp_mono hn hl hb t⟩

theorem gsStepShp_mono {ℓ u₁ u₂ : ℕ} {Pt : Type} (hu : u₁ ≤ u₂) :
    Shp.Le _ (gsStepShp ℓ u₁ Pt) (gsStepShp ℓ u₂ Pt) := by
  have hN : 4 * u₁ + 4 + 2 ^ 32 ≤ 4 * u₂ + 4 + 2 ^ 32 := by omega
  have h2u : 2 * u₁ ≤ 2 * u₂ := by omega
  have h20 : 2 ^ 20 + (4 * u₁ + 4) ≤ 2 ^ 20 + (4 * u₂ + 4) := by omega
  dsimp only [gsStepShp, Shp.Le]
  exact ⟨⟨⟨h20, le_rfl⟩, ⟨h20, le_rfl⟩⟩,
    ⟨trivial, ⟨trivial, ⟨⟨hN, hN⟩, ⟨⟨hN, hN⟩, ⟨hN,
      ⟨⟨h2u, ⟨⟨trivial, ⟨hN, hN⟩⟩, ⟨⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, trivial⟩⟩⟩⟩,
       ⟨⟨h2u, ⟨trivial, ⟨hN, hN⟩⟩⟩,
        ⟨⟨h2u, ⟨trivial, ⟨hN, hN⟩⟩⟩,
         ⟨⟨hN, hN⟩,
          ⟨⟨h2u, hN⟩,
           ⟨h2u, ⟨trivial, hN⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem sessHStepShp_mono {ℓ u₁ u₂ : ℕ} {Pt : Type} (hu : u₁ ≤ u₂) :
    Shp.Le _ (sessHStepShp ℓ u₁ Pt) (sessHStepShp ℓ u₂ Pt) := by
  dsimp only [sessHStepShp, Shp.Le]
  refine ⟨⟨⟨le_rfl, le_rfl⟩,
    ⟨⟨trivial, ⟨⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩⟩,
     ⟨⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩,
      ⟨⟨by omega, ⟨⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩⟩⟩,
       ⟨⟨by omega, by omega⟩, ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩⟩⟩⟩⟩⟩,
    ⟨by omega, ⟨⟨le_rfl, le_rfl⟩, trivial⟩⟩⟩

theorem stStepShp_mono (S : Setup) (ℓ nIO : ℕ) (Pt : Type)
    {u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) :
    Shp.Le _ (stStepShp S ℓ nIO u₁ Pt) (stStepShp S ℓ nIO u₂ Pt) := by
  have h4 : 4 * u₁ ≤ 4 * u₂ := by omega
  dsimp only [stStepShp]
  refine ⟨trivial, ?_⟩
  refine ⟨⟨h4, le_refl _ _⟩, ⟨⟨h4, le_refl _ _⟩, ⟨⟨h4, le_refl _ _⟩, ?_⟩⟩⟩
  refine ⟨⟨h4, le_refl _ _⟩, ⟨⟨h4, le_refl _ _⟩, ?_⟩⟩
  refine ⟨⟨h4, ⟨le_rfl, ⟨le_rfl, le_rfl⟩⟩⟩, ⟨⟨h4, ⟨le_rfl, ⟨le_rfl, le_rfl⟩⟩⟩, ?_⟩⟩
  exact ⟨wireTightShp_mono le_rfl h4 le_rfl _, ⟨wireTightShp_mono le_rfl h4 le_rfl _, ⟨h4, le_refl _ _⟩⟩⟩

theorem drvStepShp_mono (S : Setup) (ℓ qStart nIO : ℕ) (Pt : Type)
    {u₁ u₂ : ℕ} (hu : u₁ ≤ u₂) :
    Shp.Le (drvTy S ℓ Pt) (drvStepShp S ℓ Pt qStart nIO u₁) (drvStepShp S ℓ Pt qStart nIO u₂) := by
  have h2 : 2 * u₁ ≤ 2 * u₂ := by omega
  have hmin : min (qStart + 1) u₁ ≤ min (qStart + 1) u₂ := min_le_min_left _ hu
  dsimp only [drvStepShp, mirStepShp, instElStepShp]
  refine ⟨⟨wireTightShp_mono le_rfl h2 le_rfl _,
     ⟨wireTightShp_mono le_rfl h2 le_rfl _,
      ⟨wireTightShp_mono le_rfl h2 le_rfl _,
       ⟨h2, le_refl _ _⟩⟩⟩⟩, ?_⟩
  refine ⟨wireTightShp_mono le_rfl h2 le_rfl _,
    ⟨⟨wireTightShp_mono le_rfl h2 le_rfl _, wireTightShp_mono le_rfl h2 le_rfl _⟩, ?_⟩⟩
  refine ⟨⟨hmin, ⟨le_refl _ _, ⟨le_refl _ _, ⟨⟨le_rfl, le_rfl⟩,
    ⟨⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, gsStepShp_mono hu⟩⟩⟩⟩⟩⟩, ?_⟩
  exact ⟨⟨hmin, le_refl _ _⟩, ⟨stStepShp_mono S ℓ nIO Pt hu, ⟨trivial, trivial⟩⟩⟩

theorem caps_wireTightShp {w ℓ natCap listCap bitCap : ℕ} {Pt : Type}
    (hw64 : 64 ≤ w) (hn : Fits w natCap) (hl : Fits w listCap)
    (hb : Fits w bitCap) (hℓ : Fits w (8 * ℓ)) :
    ∀ t : Ty (atomicSig ℓ Pt), Caps w t (wireTightShp ℓ natCap listCap bitCap t)
  | .base bs => by
      have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
      cases bs <;> dsimp only [Caps, wireTightShp, wireTightBaseShp] <;> unfold Fits at hb hℓ ⊢ <;> omega
  | .unit | .bool => trivial
  | .nat => hn
  | .opt t | .tbl t => caps_wireTightShp hw64 hn hl hb hℓ t
  | .prod t u | .sum t u =>
      ⟨caps_wireTightShp hw64 hn hl hb hℓ t, caps_wireTightShp hw64 hn hl hb hℓ u⟩
  | .list t => ⟨hl, caps_wireTightShp hw64 hn hl hb hℓ t⟩

theorem castExprTy_eq_castExpr {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)}
    {t₁ t₂ : Ty S₀} (h₁ h₂ : t₁ = t₂) {e₁ e₂ : Expr O Γ t₁} (he : e₁ = e₂) :
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy h₁ e₁ = castExpr h₂ e₂ := by
  subst h₁
  have hh : h₂ = rfl := Subsingleton.elim _ _
  subst hh; subst he; rfl

theorem liftE2EExpr_dr_eq_aux {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e =
        liftE2EExpr (Pt := Pt) e := by
  intro Γ t e
  induction e with
  | op o a iha =>
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr]
      refine castExprTy_eq_castExpr _ _ ?_
      have ho := liftE2EOp_dr_eq_aux (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) o
      cases ho
      exact congrArg (Expr.op _) (castExprTy_eq_castExpr _ _ iha)
  | _ => simp [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr, *]

theorem sokPre_ret_fst {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ (.prod a b)} {Ua : Shp a} {Ub : Shp b}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) (Ua, Ub)) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.fst e)) Ua := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.fst e) = true
  · refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret (e := e) hqf he hF hS
    exact ⟨fe, se.1⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_ret fun _ _ hS =>
      ⟨trivial, (envSatG_get ℓ Pt _ _ .zero hS).1⟩)

theorem sokPre_ret_snd {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ (.prod a b)} {Ua : Shp a} {Ub : Shp b}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) (Ua, Ub)) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.snd e)) Ub := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.snd e) = true
  · refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret (e := e) hqf he hF hS
    exact ⟨fe, se.2⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_ret fun _ _ hS =>
      ⟨trivial, (envSatG_get ℓ Pt _ _ .zero hS).2⟩)

theorem sokPre_ret_len {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ (.list a)} {L : ℕ} {Sel : Shp a}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) (L, Sel)) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.len e)) L := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.len e) = true
  · refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret (e := e) hqf he hF hS
    exact ⟨fe, se.1⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_ret fun _ _ hS =>
      ⟨trivial, (envSatG_get ℓ Pt _ _ .zero hS).1⟩)

theorem sokPre_ret_inl {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ a} {Ua : Shp a} {Ub : Shp b}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) Ua) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.inl e)) (Ua, Ub) := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.inl (u := b) e) = true
  · refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret (e := e) hqf he hF hS
    exact ⟨fe, se⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_ret fun _ _ hS =>
      ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)

theorem sokPre_ret_inr {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ b} {Ua : Shp a} {Ub : Shp b}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) Ub) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.inr e)) (Ua, Ub) := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.inr (t := a) e) = true
  · refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret (e := e) hqf he hF hS
    exact ⟨fe, se⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_ret fun _ _ hS =>
      ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)

theorem sokPre_ret_some {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ε : AEnv Γ} {e : Expr _ Γ a} {Ua : Shp a}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) Ua) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.some e)) (show Shp (.opt a) from Ua) := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.some e) = true
  · refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, se⟩ := sokPre_qFree_ret (e := e) hqf he hF hS
    exact ⟨fe, se⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_ret fun _ _ hS =>
      ⟨trivial, envSatG_get ℓ Pt _ _ .zero hS⟩)

theorem sokPre_ret_not {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {ε : AEnv Γ} {e : Expr _ Γ .bool}
    (he : SOKPre w ℓ capS MP hw0 ε (.ret e) ()) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.not e)) () := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.not e) = true
  · refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    obtain ⟨fe, _⟩ := sokPre_qFree_ret (e := e) hqf he hF hS
    exact ⟨fe, trivial⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind he (sokG_ret fun _ _ _ => ⟨trivial, trivial⟩)

theorem sokPre_ret_and {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {ε : AEnv Γ} {a b : Expr _ Γ .bool}
    (ha : SOKPre w ℓ capS MP hw0 ε (.ret a) ())
    (hb : SOKPre w ℓ capS MP hw0 ε (.ret b) ()) :
    SOKPre w ℓ capS MP hw0 ε (.ret (.and a b)) () := by
  let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  by_cases hqf : qFree tbl (.and a b) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hqf
    refine sokPre_of_qFree_ret hqf fun ρ hF hS => ?_
    exact ⟨⟨(sokPre_qFree_ret hqa ha hF hS).1, (sokPre_qFree_ret hqb hb hF hS).1⟩, trivial⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ]
    rw [ite_eq_right hqf]
    exact sokG_bind ha (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) hb)
      (sokG_ret fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩))

theorem shp_zero_le {S₀ : Sig} :
    ∀ (t : Ty S₀) (s : Shp t), Shp.Le t (Shp.zero t) s
  | .base _, _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | .unit, _ | .bool, _ => trivial
  | .nat, _ => Nat.zero_le _
  | .opt t, s | .tbl t, s => shp_zero_le t s
  | .prod t u, s | .sum t u, s => ⟨shp_zero_le t s.1, shp_zero_le u s.2⟩
  | .list t, s => ⟨Nat.zero_le _, shp_zero_le t s.2⟩

/-- Reusable zero-growth `SOKPre` rule for `StartAndExtSmAux.listGetOptE`. -/
theorem sokPre_listGetOptE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {K L Sidx : ℕ} {Sel : Shp (liftTy (Pt := Pt) τ)}
    {l : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list τ)}
    {idx : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    (hFit : Fits w (Sidx + K + 1))
    (hl : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (liftE2EExpr (Pt := Pt) l)) (L, Sel))
    (hidx : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (liftE2EExpr (Pt := Pt) idx)) Sidx) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE K l idx)))
      (show Shp (.opt (liftTy (Pt := Pt) τ)) from Sel) := by
  have hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
  have h1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have h0 : Fits w 0 := Nat.pow_pos (by decide)
  have hK : Fits w K := by unfold Fits at hFit ⊢; omega
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listGetOptE
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine sokPre_ret_letE (sokPre_ret_pair hl (sokPre_ret_pair hidx (sokPre_ret_len hl))) ?_
  refine sokPre_ret_snd (Ua := min K L) ?_
  refine sokPre_ret_foldrB_qFree
    (u := .prod .nat (.opt (liftTy (Pt := Pt) τ)))
    (fun j => (j, Sel))
    rfl hK
    (sokPre_e2eExpr_aux MP hw64 hw192 hPt512 hcap8ℓ hcapFit (Γ := _ :: Γ)
      (e := .fst (.var .zero)) trivial (le_refl _ _))
    (sokPre_e2eExpr_aux MP hw64 hw192 hPt512 hcap8ℓ hcapFit (Γ := _ :: Γ)
      (e := .pair (.nat 0) (.none (t := τ))) (U := (0, Sel)) ⟨h0, trivial⟩
      ⟨le_rfl, shp_zero_le (liftTy (Pt := Pt) τ) Sel⟩)
    (fun j hj => ?_)
    (fun j hj => ⟨hj, le_refl _ _⟩)
  refine sokPre_e2eExpr_aux MP hw64 hw192 hPt512 hcap8ℓ hcapFit
    (Γ := τ :: .prod .nat (.opt τ) :: .prod (.list τ) (.prod .nat .nat) :: Γ)
    (e := .pair (.add (.fst .v1) (.nat 1))
      (.ite (.eqN (.add (.fst (.snd .v2)) (.add (.fst .v1) (.nat 1))) (.snd (.snd .v2)))
        (.some .v0) (.snd .v1)))
    ?_ ⟨le_rfl, shp_max_idem (.opt (liftTy (Pt := Pt) τ)) Sel⟩
  simp only [aExprE2E, Expr.v0, Expr.v1, Expr.v2, liftCtx, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, AEnv.get_zero,
    AEnv.get_succ]
  have hjK : j < K := lt_of_lt_of_le hj (Nat.min_le_left _ _)
  unfold Fits at hFit ⊢
  exact ⟨⟨trivial, h1, by omega⟩, ⟨⟨trivial, ⟨trivial, h1, by omega⟩, by omega⟩, trivial⟩, trivial, trivial⟩

theorem shp_max_mono {S₀ : Sig} :
    ∀ (t : Ty S₀) (a₁ a₂ b₁ b₂ : Shp t), Shp.Le t a₁ a₂ → Shp.Le t b₁ b₂ →
      Shp.Le t (Shp.max t a₁ b₁) (Shp.max t a₂ b₂)
  | .base _, _, _, _, _, h₁, h₂ => by
      dsimp only [Shp.Le, Shp.max] at *; exact ⟨by omega, by omega⟩
  | .unit, _, _, _, _, _, _ | .bool, _, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, h₁, h₂ => by dsimp only [Shp.Le, Shp.max] at *; omega
  | .opt t, a₁, a₂, b₁, b₂, h₁, h₂ | .tbl t, a₁, a₂, b₁, b₂, h₁, h₂ =>
      shp_max_mono t a₁ a₂ b₁ b₂ h₁ h₂
  | .prod t u, _, _, _, _, h₁, h₂ | .sum t u, _, _, _, _, h₁, h₂ =>
      ⟨shp_max_mono t _ _ _ _ h₁.1 h₂.1, shp_max_mono u _ _ _ _ h₁.2 h₂.2⟩
  | .list t, _, _, _, _, h₁, h₂ =>
      ⟨by dsimp only [Shp.Le, Shp.max] at *; omega, shp_max_mono t _ _ _ _ h₁.2 h₂.2⟩

/-- Reusable zero-growth `SOKPre` rule for `StartAndExtSmAux.listSetE` (`L` unchanged!). -/
theorem sokPre_listSetE {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {K L Sidx : ℕ} {Sel : Shp (liftTy (Pt := Pt) τ)}
    {l : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list τ)}
    {idx : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    {val : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ τ}
    (hFit : Fits w (Sidx + K + 1))
    (hl : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (liftE2EExpr (Pt := Pt) l)) (L, Sel))
    (hidx : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (liftE2EExpr (Pt := Pt) idx)) Sidx)
    (hval : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (liftE2EExpr (Pt := Pt) val)) Sel) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE K l idx val)))
      (L, Sel) := by
  have hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw64
  have h1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have h0 : Fits w 0 := Nat.pow_pos (by decide)
  have hK : Fits w K := by unfold Fits at hFit ⊢; omega
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Expr.v0, Expr.v1, Expr.v2, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine sokPre_ret_letE (sokPre_ret_pair hl (sokPre_ret_pair hidx (sokPre_ret_pair hval (sokPre_ret_len hl)))) ?_
  refine sokPre_ret_snd (Ua := min K L) ?_
  refine sokPre_ret_foldrB_qFree
    (u := .prod .nat (.list (liftTy (Pt := Pt) τ)))
    (fun j => (j, (j, Sel)))
    rfl hK
    (sokPre_e2eExpr_aux MP hw64 hw192 hPt512 hcap8ℓ hcapFit (Γ := _ :: Γ)
      (e := .fst (.var .zero)) trivial (le_refl _ _))
    (sokPre_e2eExpr_aux MP hw64 hw192 hPt512 hcap8ℓ hcapFit (Γ := _ :: Γ)
      (e := .pair (.nat 0) (.nil (t := τ))) (U := (0, (0, Sel))) ⟨h0, trivial⟩
      ⟨le_rfl, ⟨le_rfl, shp_zero_le (liftTy (Pt := Pt) τ) Sel⟩⟩)
    (fun j hj => ?_)
    (fun j hj => ⟨hj, ⟨hj.trans (Nat.min_le_right _ _), le_refl _ _⟩⟩)
  refine sokPre_e2eExpr_aux MP hw64 hw192 hPt512 hcap8ℓ hcapFit
    (Γ := τ :: .prod .nat (.list τ) :: .prod (.list τ) (.prod .nat (.prod τ .nat)) :: Γ)
    (e := .pair (.add (.fst .v1) (.nat 1))
      (.cons
        (.ite (.eqN (.add (.fst (.snd .v2)) (.add (.fst .v1) (.nat 1)))
                    (.snd (.snd (.snd .v2))))
          (.fst (.snd (.snd .v2))) .v0)
        (.snd .v1)))
    ?_
    ⟨le_rfl, ⟨le_rfl, Computational.Proofs.WordRAM.Compile.NatRange.le_trans _ _ _ _
      (by
        simp only [aExprE2E, Expr.v0, Expr.v1, Expr.v2, liftCtx, liftTy,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, AEnv.get_zero,
          AEnv.get_succ]
        exact shp_max_mono (liftTy (Pt := Pt) τ) _ _ _ _ (shp_max_idem (liftTy (Pt := Pt) τ) Sel) (le_refl _ _))
      (shp_max_idem (liftTy (Pt := Pt) τ) Sel)⟩⟩
  simp only [aExprE2E, Expr.v0, Expr.v1, Expr.v2, liftCtx, liftTy,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, AEnv.get_zero,
    AEnv.get_succ]
  have hjK : j < K := lt_of_lt_of_le hj (Nat.min_le_left _ _)
  unfold Fits at hFit ⊢
  exact ⟨⟨trivial, h1, by omega⟩, ⟨⟨⟨trivial, ⟨trivial, h1, by omega⟩, by omega⟩, trivial⟩, trivial, trivial⟩,
    trivial, by omega⟩

/-! ### 3.6 Headroom Bundle & Tight Query Shape `qencTightShp` -/

theorem sup_range_le_sum_range (qStart : ℕ) (qs : ℕ → ℕ) :
    Finset.sup (Finset.range qStart) qs ≤ ∑ i ∈ Finset.range qStart, qs i :=
  Finset.sup_le fun _ hi =>
    Finset.single_le_sum (f := qs) (fun _ _ => Nat.zero_le _) hi

structure PrefixHeadroom (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (Pt : Type) [BitCodec Pt] : Prop where
  hw0 : 0 < w
  hw4 : 4 ≤ w
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512
  hnIO_18 : 18 * ℓ + 2 ^ 28 + 2 ^ 23 ≤ sessionIOBound ℓ qep n
  hnIO_fit : Fits w (sessionIOBound ℓ qep n)
  hW_lt : (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
    modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
    sessionIOBound ℓ qep n + 1) * (w + 1) < 2 ^ w
  hqTot_w32 : 128 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2) < 2 ^ (w - 32)
  hqTot_w : 2 ^ 39 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2) < 2 ^ w
  hqInst_le : Finset.sup (Finset.range qStart) qs ≤ ∑ i ∈ Finset.range qStart, qs i
  hS_id : S.N_id ≤ 2 ^ 32
  hS_recv : S.N_recv ≤ 2 ^ 32
  hS_opk : S.N_opk ≤ 2 ^ 32
  hS_noopk : S.N_no_opk ≤ 2 ^ 32
  hS_sopk : S.N_send_opk ≤ 2 ^ 32
  hS_snoopk : S.N_send_no_opk ≤ 2 ^ 32

theorem prefixHeadroom_of_hyps {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ qep w n : ℕ) (hSetup : SetupFits32 S) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    PrefixHeadroom S ℓ qep w n b qStart qs Pt := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨kPt, hkPt, hPtEq⟩ := hPtW
  obtain ⟨hSid, hSrecv, hSopk, hSnoopk, hSsopk, hSsnoopk⟩ := hSetup
  set nIO := sessionIOBound ℓ qep n
  have hnIO_18 : 18 * ℓ + 2 ^ 28 + 2 ^ 23 ≤ nIO := by
    dsimp only [nIO, sessionIOBound, sessionGameAnsBound,
      CryptoVerification.E2E.Abstract.sessionAnsSlack]
    omega
  have hW_lt : (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).1 (by unfold RAMWidthOK at hW; omega)
  have hnIO_fit : Fits w nIO := by
    unfold Fits
    have h1 : nIO < (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    exact h1.trans hW_lt
  have hq32 := qTot_lt_pow_w_sub_32 S ℓ qep w n hWin b qStart qs hW
  have hqW : 2 ^ 39 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2) < 2 ^ w := by
    have hPow : 2 ^ 32 * 2 ^ (w - 32) = 2 ^ w := by
      rw [← Nat.pow_add, show 32 + (w - 32) = w by omega]
    have h1 : 2 ^ 39 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2) =
        2 ^ 32 * (128 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2)) := by ring
    rw [h1, ← hPow]
    exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide))).2 hq32
  exact
    { hw0 := hwPos hWin
      hw4 := by omega
      hw64 := hw64
      hw192 := hw192
      hPt512 := fun p => (hPtEq p).le.trans hkPt
      hnIO_18 := hnIO_18
      hnIO_fit := hnIO_fit
      hW_lt := hW_lt
      hqTot_w32 := hq32
      hqTot_w := hqW
      hqInst_le := sup_range_le_sum_range qStart qs
      hS_id := hSid
      hS_recv := hSrecv
      hS_opk := hSopk
      hS_noopk := hSnoopk
      hS_sopk := hSsopk
      hS_snoopk := hSsnoopk }

theorem PrefixHeadroom.fits_const {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) {k : ℕ} (hk : k < 2 ^ 64) :
    Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) H.hw64)

/-- Reusable `opFitsK * w * (io + 1) < 2 ^ w` bound from `PrefixHeadroom` whenever
`io ≤ 80 * nIO + 2 ^ 48` (covers all pure ops including `spqrStateSplit` and `spqrStateJoin`). -/
theorem PrefixHeadroom.fits_opIo {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) {io : ℕ}
    (hio : io ≤ 120 * sessionIOBound ℓ qep n + 2 ^ 48) :
    Fits w (opFitsK * w * (io + 1)) := by
  set nIO := sessionIOBound ℓ qep n
  by_cases hn45 : nIO ≤ 2 ^ 45
  · have hio52 : io + 1 ≤ 2 ^ 52 + 1 := by omega
    have hw192 : w ≤ 192 := H.hw192
    have hmul : opFitsK * w * (io + 1) ≤ 16 * 192 * (2 ^ 52 + 1) := by
      dsimp only [opFitsK]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) hio52
    exact lt_of_le_of_lt hmul (H.fits_const (by decide))
  · have h1024 : 1024 * (nIO + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      show 1024 * (nIO + 1) ≤
        65536 * CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart
          (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ +
        1024 * ((b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 1) * (nIO + 1)) + 1024
      have hmul : nIO + 1 ≤ (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 1) * (nIO + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have := Nat.mul_le_mul_left 1024 hmul
      omega
    have hio_lt : opFitsK * (io + 1) ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1 := by
      dsimp only [opFitsK]
      omega
    have hmul : opFitsK * w * (io + 1) ≤
        (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) := by
      calc opFitsK * w * (io + 1)
          = (opFitsK * (io + 1)) * w := by ring
        _ ≤ (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
              modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) :=
            Nat.mul_le_mul hio_lt (by omega)
    exact lt_of_le_of_lt hmul H.hW_lt

theorem PrefixHeadroom.cap8ℓ {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) :
    18 * ℓ + 2 ^ 26 ≤ sessionIOBound ℓ qep n := by
  have := H.hnIO_18; omega

@[expose] def PrefixHeadroom.linCap {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (_H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) : ℕ :=
  1000 * sessionIOBound ℓ qep n +
    2 ^ 38 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2)

@[expose] def PrefixHeadroom.ioLinCap {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (_H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) : ℕ :=
  120 * sessionIOBound ℓ qep n + 2 ^ 48

theorem PrefixHeadroom.fits_linear {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) {x : ℕ}
    (hx : x ≤ 1000 * sessionIOBound ℓ qep n +
      2 ^ 38 * (b.q_total + qStart + (∑ i ∈ Finset.range qStart, qs i) + 2)) :
    Fits w x := by
  set nIO := sessionIOBound ℓ qep n
  set qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  have h1024 : 1024 * (nIO + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    show 1024 * (nIO + 1) ≤
      65536 * CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart
        (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) qep ℓ +
      1024 * ((qTot + 1) * (nIO + 1)) + 1024
    have hmul : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have := Nat.mul_le_mul_left 1024 hmul
    omega
  have h1 : 1000 * nIO + 1 ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1 := by omega
  have h2 : 2 * (1000 * nIO) < 2 ^ w := by
    calc 2 * (1000 * nIO)
        < (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
            modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) := by
          have hw2 : 2 ≤ w + 1 := by have := H.hw64; omega
          have := Nat.mul_le_mul h1 hw2
          omega
      _ < 2 ^ w := H.hW_lt
  have h3 := H.hqTot_w
  unfold Fits
  omega

@[expose] def qencTightShp (S : Setup) (ℓ w nIO : ℕ) (Pt : Type) :
    Shp (e2eTargetGameCodecSat S ℓ Pt w).Q :=
  wireTightShp ℓ (2 ^ (w - 2)) 0 nIO (e2eTargetGameCodecSat S ℓ Pt w).Q

mutual
  @[expose] def FinFits32Lay {ℓ : ℕ} {Pt : Type} :
      {t : Ty (atomicSig ℓ Pt)} → Lay t → Prop
    | _, .unit | _, .bool => True
    | _, .nat | _, .natFix _ | _, .list _ => False
    | _, .base bs _ =>
        match bs with
        | .fin m => m ≤ 2 ^ 32
        | .ghostSt | .pt | .binSt => False
        | _ => True
    | _, .opt L => FinFits32Lay L
    | _, .sum L₁ L₂ | _, .prod L₁ L₂ => FinFits32Lay L₁ ∧ FinFits32Lay L₂
    | _, .tag T => FinFits32Tag T

  @[expose] def FinFits32Tag {ℓ : ℕ} {Pt : Type} :
      {t : Ty (atomicSig ℓ Pt)} → Computational.Proofs.WordRAM.Native.Layout.TagLay t → Prop
    | _, .one L => FinFits32Lay L
    | _, .cons L T => FinFits32Lay L ∧ FinFits32Tag T
end

theorem satG_fin_of_le32 {ℓ m : ℕ} {Pt : Type} [BitCodec Pt]
    (hm : m ≤ 2 ^ 32) (i : Fin m) :
    SatG ℓ Pt (.base (.fin m)) (wireTightBaseShp ℓ 0 (.fin m)) i := by
  have hi : i.val < 2 ^ 32 := lt_of_lt_of_le i.isLt hm
  have hb : max 1 (bits i.val) ≤ 32 := by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · rw [h0]; decide
    · have hlog : Nat.log 2 i.val < 32 :=
        (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 hi
      unfold bits; omega
  have henc : (BitCodec.encode i.val).length ≤ 66 := by
    have h1 := encode_nat_length_le i.val
    omega
  exact ⟨hb, henc⟩

mutual
  theorem satG_wireTightShp_of_layEnc_le {ℓ natCap nIO : ℕ} {Pt : Type} [BitCodec Pt] :
      ∀ {t : Ty (atomicSig ℓ Pt)} (L : Lay t) (v : t.denote),
        FinFits32Lay L →
        (layEnc (aEnc ℓ Pt) L v).length ≤ nIO →
        SatG ℓ Pt t (wireTightShp ℓ natCap 0 nIO t) v
    | _, .unit, _, _, _ | _, .bool, _, _, _ => trivial
    | _, .nat, _, hf, _ | _, .natFix _, _, hf, _ | _, .list _, _, hf, _ => False.elim hf
    | _, .base bs _, v, hf, hlen => by
        simp only [layEnc] at hlen
        cases bs with
        | pbytes k =>
            have h9 := aEnc_pbytes_length ℓ Pt k v
            have hx : v.length ≤ nIO / 9 := by omega
            refine ⟨?_, hlen⟩
            show (v.length + k.val - 1) / k.val ≤ (nIO / 9) / k.val + 1
            calc (v.length + k.val - 1) / k.val
                ≤ (nIO / 9 + k.val) / k.val :=
                  Nat.div_le_div_right (by have := k.pos; omega)
              _ = (nIO / 9) / k.val + 1 := Nat.add_div_right _ k.pos
        | bytes k =>
            have h9 := aEnc_bytes_length ℓ Pt k v
            have hx : v.length ≤ nIO / 9 := by omega
            refine ⟨?_, hlen⟩
            show (v.length + k.val - 1) / k.val ≤ (nIO / 9) / k.val + 1
            calc (v.length + k.val - 1) / k.val
                ≤ (nIO / 9 + k.val) / k.val :=
                  Nat.div_le_div_right (by have := k.pos; omega)
              _ = (nIO / 9) / k.val + 1 := Nat.add_div_right _ k.pos
        | fin m => exact satG_fin_of_le32 hf v
        | pu32 | u32 =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 32 from encode_bv_length _]⟩
        | u8 =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 8 from encode_bv_length _]⟩
        | u64 =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 64 from encode_bv_length _]⟩
        | bv128 =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 128 from encode_bv_length _]⟩
        | bv256 =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 256 from encode_bv_length _]⟩
        | bv512 =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by rw [show (aEnc ℓ Pt _ v).length = 512 from encode_bv_length _]⟩
        | pk =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by show (BitCodec.encode v.bytes).length ≤ 256; rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]⟩
        | idKey =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            exact ⟨by decide, by show (BitCodec.encode v.publicKey.bytes).length ≤ 256; rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]⟩
        | plain =>
            dsimp only [SatG, Sat, wireTightShp, wireTightBaseShp, atomicSig, AtomicSort.blocks]
            refine ⟨by omega, ?_⟩
            show (BitCodec.encode v).length ≤ 8 * ℓ
            rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]
        | ghostSt | pt | binSt => exact False.elim hf
    | _, .opt _, none, _, _ => trivial
    | _, .opt L, some a, hf, hlen =>
        satG_wireTightShp_of_layEnc_le L a hf
          (by simp only [layEnc, List.length_cons] at hlen; omega)
    | _, .prod L₁ L₂, (a, b), hf, hlen => by
        obtain ⟨hf₁, hf₂⟩ := hf
        simp only [layEnc, List.length_append] at hlen
        exact ⟨satG_wireTightShp_of_layEnc_le L₁ a hf₁ (by omega),
          satG_wireTightShp_of_layEnc_le L₂ b hf₂ (by omega)⟩
    | _, .sum L₁ _, .inl a, hf, hlen =>
        satG_wireTightShp_of_layEnc_le L₁ a hf.1
          (by simp only [layEnc, List.length_cons] at hlen; omega)
    | _, .sum _ L₂, .inr b, hf, hlen =>
        satG_wireTightShp_of_layEnc_le L₂ b hf.2
          (by simp only [layEnc, List.length_cons] at hlen; omega)
    | _, .tag T, v, hf, hlen => by
        rw [Computational.Proofs.WordRAM.Native.DesTag.layEnc_tag, List.length_append] at hlen
        exact satG_wireTightShp_of_tagPay_le T v hf (by omega)

  theorem satG_wireTightShp_of_tagPay_le {ℓ natCap nIO : ℕ} {Pt : Type} [BitCodec Pt] :
      ∀ {t : Ty (atomicSig ℓ Pt)} (T : Computational.Proofs.WordRAM.Native.Layout.TagLay t)
        (v : t.denote),
        FinFits32Tag T →
        (Computational.Proofs.WordRAM.Native.Layout.tagPay (aEnc ℓ Pt) T v).length ≤ nIO →
        SatG ℓ Pt t (wireTightShp ℓ natCap 0 nIO t) v
    | _, .one L, v, hf, hlen =>
        satG_wireTightShp_of_layEnc_le L v hf
          (by rwa [Computational.Proofs.WordRAM.Native.DesTag.tagPay_one] at hlen)
    | _, .cons L _, .inl a, hf, hlen =>
        satG_wireTightShp_of_layEnc_le L a hf.1
          (by rwa [Computational.Proofs.WordRAM.Native.DesTag.tagPay_inl] at hlen)
    | _, .cons _ T, .inr b, hf, hlen =>
        satG_wireTightShp_of_tagPay_le T b hf.2
          (by rwa [Computational.Proofs.WordRAM.Native.DesTag.tagPay_inr] at hlen)
end

theorem finFits32Lay_sidLayA {ℓ : ℕ} {Pt : Type} {S : Setup} (hS : SetupFits32 S) :
    FinFits32Lay (CompGameDesSer.sidLayA (ℓ := ℓ) (Pt := Pt) S) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  dsimp only [CompGameDesSer.sidLayA, Computational.Proofs.WordRAM.Native.DesSlope.finLayGen,
    FinFits32Lay, FinFits32Tag]
  exact ⟨⟨h1, h5⟩, ⟨h1, h6⟩, ⟨h1, h2, h3⟩, ⟨h1, h2, h4⟩⟩

theorem finFits32Lay_keyIndQLayA {ℓ : ℕ} {Pt : Type} {S : Setup} (hS : SetupFits32 S) :
    FinFits32Lay (CompGameDesSer.keyIndQLayA (ℓ := ℓ) (Pt := Pt) S) := by
  have hsid := finFits32Lay_sidLayA (ℓ := ℓ) (Pt := Pt) hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have hbnd : FinFits32Lay (CompGameDesSer.bundleLayA (ℓ := ℓ) (Pt := Pt)) := by
    dsimp only [CompGameDesSer.bundleLayA, Computational.Proofs.WordRAM.Native.PqLay.pbLay,
      Computational.Proofs.WordRAM.Native.DesSlope.pu32LayGen, FinFits32Lay]
    trivial
  have hhdr : FinFits32Lay (CompGameDesSer.hdrLayA (ℓ := ℓ) (Pt := Pt)) := by
    dsimp only [CompGameDesSer.hdrLayA, Computational.Proofs.WordRAM.Native.PqLay.pbLay,
      Computational.Proofs.WordRAM.Native.DesSlope.pu32LayGen, FinFits32Lay]
    trivial
  dsimp only [CompGameDesSer.keyIndQLayA, CompGameDesSer.unitLayA,
    Computational.Proofs.WordRAM.Native.PqLay.pbLay,
    Computational.Proofs.WordRAM.Native.DesSlope.finLayGen, FinFits32Lay, FinFits32Tag]
  exact ⟨h1, h1, ⟨h1, h2⟩, ⟨h1, h2, h3⟩, ⟨h1, h5, hbnd⟩, ⟨h1, h6, hbnd⟩,
    ⟨h1, h2, h3, hhdr⟩, ⟨h1, h2, h4, hhdr⟩, hsid, trivial, trivial, hsid, trivial, ⟨h1, h2⟩⟩

theorem satG_smQenc_of_encode_le {ℓ natCap nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {sq : (SessG ℓ).Domain} (hlen : (BitCodec.encode sq).length ≤ nIO) :
    SatG ℓ Pt (smQT (ℓ := ℓ) (Pt := Pt)) (wireTightShp ℓ natCap 0 nIO _)
      (smQenc (ℓ := ℓ) (Pt := Pt) sq) := by
  have hplain : ∀ m : Plain ℓ,
      SatG ℓ Pt (.base .plain) (wireTightBaseShp ℓ nIO .plain) m := by
    intro m
    dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
    exact ⟨by omega,
      by show (BitCodec.encode m).length ≤ 8 * ℓ; rw [Computational.Proofs.WordRAM.Native.SessLay.vector_bv8_length]⟩
  have hbv512 : ∀ r : Option (BitVec 512),
      SatG ℓ Pt (.opt (.base .bv512)) (wireTightBaseShp ℓ nIO .bv512) r := by
    rintro (_ | r)
    · trivial
    · dsimp only [SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks]
      exact ⟨by decide, by show (BitCodec.encode r).length ≤ 512; rw [encode_bv_length]⟩
  rcases sq with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | p
  · exact ⟨trivial, hplain m, hbv512 r⟩
  · exact ⟨trivial, hplain m0, hplain m1, hbv512 r⟩
  · refine ⟨trivial, ?_⟩
    have hc : (BitCodec.encode c).length ≤ nIO := by
      change (false :: false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ nIO at hlen
      simp only [List.length_cons, List.length_append] at hlen
      omega
    have h9 : (aEnc ℓ Pt (.bytes 32) c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
    have hencEq : (aEnc ℓ Pt (.bytes 32) c).length = (BitCodec.encode c).length := rfl
    have hclen : c.length ≤ nIO / 9 := by omega
    refine ⟨?_, hencEq ▸ hc⟩
    show (c.length + 31) / 32 ≤ (nIO / 9) / 32 + 1
    calc (c.length + 31) / 32 ≤ (nIO / 9 + 32) / 32 := Nat.div_le_div_right (by omega)
      _ = (nIO / 9) / 32 + 1 := Nat.add_div_right _ (by decide)
  · refine ⟨trivial, ?_⟩
    have hc : (BitCodec.encode c).length ≤ nIO := by
      change (false :: true :: (BitCodec.encode p ++ BitCodec.encode c)).length ≤ nIO at hlen
      simp only [List.length_cons, List.length_append] at hlen
      omega
    have h9 : (aEnc ℓ Pt (.bytes 32) c).length = 9 * c.length + 1 := aEnc_bytes_length ℓ Pt 32 c
    have hencEq : (aEnc ℓ Pt (.bytes 32) c).length = (BitCodec.encode c).length := rfl
    have hclen : c.length ≤ nIO / 9 := by omega
    refine ⟨?_, hencEq ▸ hc⟩
    show (c.length + 31) / 32 ≤ (nIO / 9) / 32 + 1
    calc (c.length + 31) / 32 ≤ (nIO / 9 + 32) / 32 := Nat.div_le_div_right (by omega)
      _ = (nIO / 9) / 32 + 1 := Nat.add_div_right _ (by decide)
  · trivial

theorem satG_qenc_of_qIn {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO : ℕ} (hS : SetupFits32 S)
    {t : (BhG S ℓ).Domain} (hq : (BitCodec.encode t).length ≤ nIO) :
    SatG ℓ Pt _ (qencTightShp S ℓ w nIO Pt) ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hklen : (BitCodec.encode kq).length ≤ nIO := by
      change (false :: false :: BitCodec.encode kq).length ≤ nIO at hq
      simpa using le_trans (Nat.le_succ _) (Nat.le_of_succ_le hq)
    rw [← CompGameDesSer.keyIndQLayA_layEnc (ℓ := ℓ) (Pt := Pt) S kq] at hklen
    show SatG ℓ Pt _ (wireTightShp ℓ (2 ^ (w - 2)) 0 nIO _)
      (_root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq)
    exact satG_wireTightShp_of_layEnc_le _ _ (finFits32Lay_keyIndQLayA hS) hklen
  · cases cq with
    | startDR sid =>
        have hslen : (BitCodec.encode sid).length ≤ nIO := by
          change (false :: true :: BitCodec.encode sid).length ≤ nIO at hq
          simpa using le_trans (Nat.le_succ _) (Nat.le_of_succ_le hq)
        rw [← CompGameDesSer.sidLayA_layEnc (ℓ := ℓ) (Pt := Pt) S sid] at hslen
        show SatG ℓ Pt _ (wireTightShp ℓ (2 ^ (w - 2)) 0 nIO _)
          (_root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid)
        exact satG_wireTightShp_of_layEnc_le _ _ (finFits32Lay_sidLayA hS) hslen
  · have hsqlen : (BitCodec.encode sq).length ≤ nIO := by
      change (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length ≤ nIO at hq
      simp only [List.length_cons, List.length_append] at hq
      omega
    exact ⟨Nat.min_le_right _ _, satG_smQenc_of_encode_le hsqlen⟩

theorem valFitsW_qenc_of_qIn {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hS : SetupFits32 S) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {t : (BhG S ℓ).Domain} (hq : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n) :
    ValFitsW w (aEnc ℓ Pt) _ ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := by
  have hnFit : Fits w (2 ^ (w - 2)) :=
    Nat.pow_lt_pow_right (by decide) (by have := H.hw64; omega)
  have hℓFit : Fits w (8 * ℓ) := by
    have := H.hnIO_18; have := H.hnIO_fit; unfold Fits at *; omega
  exact valFitsW_of_satG (ℓ := ℓ) (Pt := Pt) (w := w) _
    (qencTightShp S ℓ w (sessionIOBound ℓ qep n) Pt) _
    (caps_wireTightShp H.hw64 hnFit (Nat.pow_pos (by decide)) H.hnIO_fit hℓFit _)
    (satG_qenc_of_qIn hS hq)

theorem caps_of_shpFitsUniform {ℓ w nC lC wC bC : ℕ} {Pt : Type}
    (hn : Fits w nC) (hl : Fits w lC) (hb : Fits w bC) (h25 : Fits w (2 ^ 25)) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t),
      shpFitsUniform nC lC wC bC t s → Caps w t s
  | .base .ghostSt, _, hf => Nat.lt_of_le_of_lt hf.1 h25
  | .base bs, s, hf => by
      cases bs with
      | ghostSt => exact Nat.lt_of_le_of_lt hf.1 h25
      | _ => exact Nat.lt_of_le_of_lt hf.2 hb
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hf => Nat.lt_of_le_of_lt hf hn
  | .opt t, s, hf | .tbl t, s, hf => caps_of_shpFitsUniform hn hl hb h25 t s hf
  | .prod t u, s, hf | .sum t u, s, hf =>
      ⟨caps_of_shpFitsUniform hn hl hb h25 t s.1 hf.1,
       caps_of_shpFitsUniform hn hl hb h25 u s.2 hf.2⟩
  | .list t, s, hf =>
      ⟨Nat.lt_of_le_of_lt hf.1 hl, caps_of_shpFitsUniform hn hl hb h25 t s.2 hf.2⟩

theorem caps_prefixStepShp {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {u : ℕ} (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2) :
    Caps w _ (prefixStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u) := by
  set qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  set nIO := sessionIOBound ℓ qep n
  have hpow : 2 ^ (w - 32) ≤ 2 ^ 160 := Nat.pow_le_pow_right (by decide) (by have := H.hw192; omega)
  have hq191 : 8 * qTot + 12 ≤ 2 ^ 191 := by
    have h160 : (2 : ℕ) ^ 160 ≤ 2 ^ 191 := Nat.pow_le_pow_right (by decide) (by decide)
    have := H.hqTot_w32
    omega
  have h2w : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) H.hw64
  have h25 : Fits w (2 ^ 25) := lt_of_lt_of_le (by decide : 2 ^ 25 < 2 ^ 64) h2w
  have hnC : Fits w (4 * (2 * qTot + 2) + 4 + 2 ^ 32) := by
    have := H.hqTot_w; unfold Fits; omega
  have hlC : Fits w (max (qStart + 1) (8 * qTot + 8)) := by
    have := H.hqTot_w; unfold Fits; omega
  have hbC : Fits w (max (18 * ℓ + 2 ^ 25) (9 * nIO + 2 ^ 17)) := by
    have := H.hnIO_18
    have h25_eq : (2 : ℕ) ^ 25 = 33554432 := by decide
    have h17_eq : (2 : ℕ) ^ 17 = 131072 := by decide
    exact H.fits_linear (by omega)
  exact caps_of_shpFitsUniform hnC hlC hbC h25 _ _
    (shpFitsUniform_prefixStepShp S ℓ qep n qStart qTot u Pt hu hq191)
theorem valFitsW_prefixStepShp {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {u : ℕ} (hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    {s : (Ty.prod (drvTy S ℓ Pt)
      (.list (Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl.sessHTy ℓ Pt))).denote}
    (hs : SatG ℓ Pt _ (prefixStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u) s) :
    ValFitsW w (aEnc ℓ Pt) _ s :=
  valFitsW_of_satG _ _ s (caps_prefixStepShp H hu) hs

/-- Reusable `SOKPre` rule for `StartAndExtSm.corrTblE` (and `rfl`-equal `corrTblOfListE` /
`corrPrinsTblE`). -/
theorem sokPre_corrTblE {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {nCorr L : ℕ}
    {corrPrinsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.list (CryptoVerification.E2E.Costed.FinT S.N_id))}
    (hqf : qFreeE2E corrPrinsE = true)
    (hFit : Fits w nCorr)
    (hl : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) corrPrinsE)) (L, (32, 66))) :
    SOKPre w ℓ capS MP H.hw0 ε
      (.ret (liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.StartAndExtSm.corrTblE nCorr corrPrinsE)))
      () := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.corrTblE
  dsimp only [Expr.v0, Expr.v1, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  let stepOpE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.FinT S.N_id :: .tbl .bool :: Γ) .nat :=
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp (.finVal S.N_id) (.var .zero)
  have hqf_all : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (.foldrB nCorr (liftE2EExpr (Pt := Pt) corrPrinsE) (.tconst (.bool false))
        (.tset (.var (.succ .zero)) (liftE2EExpr (Pt := Pt) stepOpE) (.bool true))) = true := by
    dsimp only [qFree]
    rw [qFree_liftE2EExpr_aux MP corrPrinsE, hqf, qFree_liftE2EExpr_aux MP stepOpE]
    rfl
  refine sokPre_ret_foldrB_qFree (u := .tbl .bool) (fun _ => ()) hqf_all hFit hl
    (sokPre_e2eExpr_aux MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (Γ := Γ)
      (e := .tconst (.bool false)) trivial trivial)
    (fun _ _ => ?_)
    (fun _ _ => trivial)
  refine sokPre_e2eExpr_aux MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
    (Γ := CryptoVerification.E2E.Costed.FinT S.N_id :: .tbl .bool :: Γ)
    (e := .tset (.var (.succ .zero)) stepOpE (.bool true))
    ?_ trivial
  have hSidFit : Fits w (S.N_id - 1) := by have := H.hS_id; exact H.fits_const (by omega)
  have hIo : Fits w (opFitsK * w * ((e2ePureHooksG ℓ Pt).opIo (.finVal S.N_id) (32, 66) + 1)) := by
    refine H.fits_opIo ?_
    simp only [e2ePureHooksG, outerPureHooks,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride, isOuterPureExtra,
      overrideHooks, genOpHooks, fitB, atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
      _root_.ReductionDsl.AtomicPureOp.cod, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.ReductionDsl.Ty.ioCap, atomicSig, _root_.ReductionDsl.AtomicSort.ioCap, FinT, ite_self]
    omega
  dsimp only [stepOpE, aExprE2E, e2eOpEvalE2E, e2ePreOpObl, e2eTblOpShp,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_dom,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Caps, AEnv.get]
  exact ⟨trivial, ⟨trivial, hSidFit, hIo⟩, trivial⟩

/-- Reusable length-preserving `SOKPre` rule for filter-style `.foldrB K l .nil (.ite cond (.cons .v0 .v1) .v1)`. -/
theorem sokPre_filterFoldrB {w ℓ capS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {K L : ℕ} {Sel : Shp (liftTy (Pt := Pt) τ)}
    {l : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list τ)}
    {cond : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (τ :: .list τ :: Γ) .bool}
    (hqfl : qFreeE2E l = true) (hqfc : qFreeE2E cond = true)
    (hK : Fits w K)
    (hl : SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε (.ret (liftE2EExpr (Pt := Pt) l)) (L, Sel))
    (hcond : ∀ j < min K L,
      SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64)
        (.cons Sel (.cons (j, Sel) ε)) (.ret (liftE2EExpr (Pt := Pt) cond)) ()) :
    SOKPre w ℓ capS MP (Nat.lt_of_lt_of_le (by decide) hw64) ε
      (.ret (liftE2EExpr (Pt := Pt) (.foldrB K l .nil (.ite cond (.cons .v0 .v1) .v1))))
      (min K L, Sel) := by
  dsimp only [Expr.v0, Expr.v1, liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hqf_all : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (.foldrB K (liftE2EExpr (Pt := Pt) l) .nil
        (.ite (liftE2EExpr (Pt := Pt) cond) (.cons (.var .zero) (.var (.succ .zero))) (.var (.succ .zero)))) = true := by
    dsimp only [qFree]
    rw [qFree_liftE2EExpr_aux MP l, hqfl, qFree_liftE2EExpr_aux MP cond, hqfc]
    rfl
  refine sokPre_ret_foldrB_qFree
    (u := .list (liftTy (Pt := Pt) τ))
    (fun j => (j, Sel))
    hqf_all hK hl
    (sokPre_e2eExpr_aux MP hw64 hw192 hPt512 hcap8ℓ hcapFit (Γ := Γ)
      (e := .nil (t := τ)) (U := (0, Sel)) trivial ⟨le_rfl, shp_zero_le (liftTy (Pt := Pt) τ) Sel⟩)
    (fun j hj => ?_)
    (fun j hj => ⟨hj, le_refl _ _⟩)
  have hqj : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) cond) = true := by
    rw [qFree_liftE2EExpr_aux MP cond]; exact hqfc
  have hjFit : Fits w (j + 1) := by
    have hjK : j < K := lt_of_lt_of_le hj (Nat.min_le_left _ _)
    unfold Fits at hK ⊢; omega
  have hqf_step : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (.ite (liftE2EExpr (Pt := Pt) cond) (.cons (.var .zero) (.var (.succ .zero))) (.var (.succ .zero))) = true := by
    dsimp only [qFree]; rw [hqj]; rfl
  refine sokPre_of_qFree_ret hqf_step fun ρ hF hS => ?_
  obtain ⟨fc, _⟩ := sokPre_qFree_ret hqj (hcond j hj) hF hS
  have hs0 : SatG ℓ Pt (liftTy (Pt := Pt) τ) Sel (ρ.get .zero) := envSatG_get ℓ Pt _ _ .zero hS
  have hs1 : SatG ℓ Pt (.list (liftTy (Pt := Pt) τ)) (j, Sel) (ρ.get (.succ .zero)) :=
    envSatG_get ℓ Pt _ _ (.succ .zero) hS
  refine ⟨⟨fc, ?_⟩, ?_⟩
  · dsimp only [exprFitsW]
    split
    · exact ⟨trivial, trivial, Nat.lt_of_le_of_lt (Nat.add_le_add_right hs1.1 1) hjFit⟩
    · exact trivial
  · dsimp only [Expr.eval]
    split
    · exact ⟨Nat.add_le_add_right hs1.1 1, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hmem
        · exact hs0
        · exact hs1.2 x hmem⟩
    · exact ⟨Nat.le_succ_of_le hs1.1, hs1.2⟩

/-! ### 3.7 `cast`-Free `e2eOpEvalE2E` Tables & `qFree`-Agnostic `SOKPre` Combinators -/

@[simp] theorem liftE2EExpr_dr_eq {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e =
      liftE2EExpr (Pt := Pt) e :=
  liftE2EExpr_dr_eq_aux e

@[expose] def e2ePureOpShpOf (ℓ : ℕ) (Pt : Type) (H : OpHooks (atomicPureOps ℓ Pt)) :
    (p : CryptoVerification.E2E.Costed.E2EPureOp) →
      Shp (liftTy (Pt := Pt) (p.dom ℓ)) →
      Shp (liftTy (Pt := Pt) (p.cod ℓ))
  | .pbytesLit w v, s => H.opShp (.pbytesLit w v) s
  | .pbytesCat m n, s => H.opShp (.pbytesCat m n) s
  | .pbytesCons b w, s => H.opShp (.pbytesCons b w) s
  | .pbytesWiden w d, s => H.opShp (.pbytesWiden w d) s
  | .pbytesTakeK w k, s => H.opShp (.pbytesTakeK w k) s
  | .pbytesTake w, s => H.opShp (.pbytesTake w) s
  | .pbytesDrop w, s => H.opShp (.pbytesDrop w) s
  | .pbytesLen w, s => H.opShp (.pbytesLen w) s
  | .pbytesEq m n, s => H.opShp (.pbytesEq m n) s
  | .bytesLit w v, s => H.opShp (.bytesLit w v) s
  | .bytesCat m n, s => H.opShp (.bytesCat m n) s
  | .bytesCons b w, s => H.opShp (.bytesCons b w) s
  | .bytesWiden w d, s => H.opShp (.bytesWiden w d) s
  | .bytesTakeK w k, s => H.opShp (.bytesTakeK w k) s
  | .bytesTake w, s => H.opShp (.bytesTake w) s
  | .bytesDrop w, s => H.opShp (.bytesDrop w) s
  | .bytesLen w, s => H.opShp (.bytesLen w) s
  | .bytesEq m n, s => H.opShp (.bytesEq m n) s
  | .bytesLtOp m n, s => H.opShp (.bytesLtOp m n) s
  | .pbytesToBytes w, s => H.opShp (.pbytesToBytes w) s
  | .bytesToPbytes w, s => H.opShp (.bytesToPbytes w) s
  | .pu32Lit k, s => H.opShp (.pu32Lit k) s
  | .pu32OfNat, s => H.opShp .pu32OfNat s
  | .pu32ToNat, s => H.opShp .pu32ToNat s
  | .pu32Eq, s => H.opShp .pu32Eq s
  | .pu32ToU32, s => H.opShp .pu32ToU32 s
  | .u32ToPu32, s => H.opShp .u32ToPu32 s
  | .u8Lit v, s => H.opShp (.u8Lit v) s
  | .u8OfNat, s => H.opShp .u8OfNat s
  | .u8ToNat, s => H.opShp .u8ToNat s
  | .u8Eq, s => H.opShp .u8Eq s
  | .u8Lt, s => H.opShp .u8Lt s
  | .u32Lit v, s => H.opShp (.u32Lit v) s
  | .u32OfNat, s => H.opShp .u32OfNat s
  | .u32ToNat, s => H.opShp .u32ToNat s
  | .u32Eq, s => H.opShp .u32Eq s
  | .u32Lt, s => H.opShp .u32Lt s
  | .u32Add, s => H.opShp .u32Add s
  | .u32Sub, s => H.opShp .u32Sub s
  | .u32BeBytes, s => H.opShp .u32BeBytes s
  | .u64Lit v, s => H.opShp (.u64Lit v) s
  | .u64OfNat, s => H.opShp .u64OfNat s
  | .u64ToNat, s => H.opShp .u64ToNat s
  | .u64Eq, s => H.opShp .u64Eq s
  | .u64Lt, s => H.opShp .u64Lt s
  | .u64Add, s => H.opShp .u64Add s
  | .u64Sub, s => H.opShp .u64Sub s
  | .u64Trunc8, s => H.opShp .u64Trunc8 s
  | .finVal n, s => H.opShp (.finVal n) s
  | .finEq n, s => H.opShp (.finEq n) s
  | .bv128Eq, s => H.opShp .bv128Eq s
  | .bv256Lit v, s => H.opShp (.bv256Lit v) s
  | .bv256Eq, s => H.opShp .bv256Eq s
  | .bv256ToPbytes32, s => H.opShp .bv256ToPbytes32 s
  | .pbytesToBv256, s => H.opShp .pbytesToBv256 s
  | .bv256ToBytes32, s => H.opShp .bv256ToBytes32 s
  | .bytesToBv256, s => H.opShp .bytesToBv256 s
  | .bv512Lit v, s => H.opShp (.bv512Lit v) s
  | .bv512ToBytes64, s => H.opShp .bv512ToBytes64 s
  | .idKeyOfPbytes, s => H.opShp .idKeyOfPbytes s
  | .idKeySerialize, s => H.opShp .idKeySerialize s
  | .idKeyEq, s => H.opShp .idKeyEq s
  | .pkOfPbytes, s => H.opShp .pkOfPbytes s
  | .pkDeserialize, s => H.opShp .pkDeserialize s
  | .pkSerialize, s => H.opShp .pkSerialize s
  | .pkEq, s => H.opShp .pkEq s
  | .plainDefault, s => H.opShp .plainDefault s
  | .plainToBytes, s => H.opShp .plainToBytes s
  | .bytesToPlain, s => H.opShp .bytesToPlain s
  | .plainEq, s => H.opShp .plainEq s
  | .checkShortCiphertext, s => H.opShp .checkShortCiphertext s
  | .parsePreKeyWire, s => H.opShp .parsePreKeyWire s
  | .partneredInnerBytes, s => H.opShp .partneredInnerBytes s
  | .wireInnerBytes, s => H.opShp .wireInnerBytes s
  | .splitWhisperWire, s => H.opShp .splitWhisperWire s
  | .isValidSignalWire, s => H.opShp .isValidSignalWire s
  | .signalMsgParse, s => H.opShp .signalMsgParse s
  | .wrapWhisperWire, s => H.opShp .wrapWhisperWire s
  | .wrapPreKeyWire, s => H.opShp .wrapPreKeyWire s
  | .spqrParsePreamble, s => H.opShp .spqrParsePreamble s
  | .spqrAssembleMsg, s => H.opShp .spqrAssembleMsg s
  | .spqrStateSplit, s => H.opShp .spqrStateSplit s
  | .spqrStateJoin, s => H.opShp .spqrStateJoin s
  | .ghostStateSplit, s => H.opShp .ghostStateSplit s
  | .ghostStateJoin, s => H.opShp .ghostStateJoin s
  | .encodeSessionRecord, s => H.opShp .encodeSessionRecord s

@[expose] def e2ePureOpShp (ℓ : ℕ) (Pt : Type) :
    (p : CryptoVerification.E2E.Costed.E2EPureOp) →
      Shp (liftTy (Pt := Pt) (p.dom ℓ)) →
      Shp (liftTy (Pt := Pt) (p.cod ℓ)) :=
  e2ePureOpShpOf ℓ Pt (e2ePureHooksG ℓ Pt)

@[expose] def e2ePureOpIoOf (ℓ : ℕ) (Pt : Type) (H : OpHooks (atomicPureOps ℓ Pt)) :
    (p : CryptoVerification.E2E.Costed.E2EPureOp) →
      Shp (liftTy (Pt := Pt) (p.dom ℓ)) → ℕ
  | .pbytesLit w v, s => H.opIo (.pbytesLit w v) s
  | .pbytesCat m n, s => H.opIo (.pbytesCat m n) s
  | .pbytesCons b w, s => H.opIo (.pbytesCons b w) s
  | .pbytesWiden w d, s => H.opIo (.pbytesWiden w d) s
  | .pbytesTakeK w k, s => H.opIo (.pbytesTakeK w k) s
  | .pbytesTake w, s => H.opIo (.pbytesTake w) s
  | .pbytesDrop w, s => H.opIo (.pbytesDrop w) s
  | .pbytesLen w, s => H.opIo (.pbytesLen w) s
  | .pbytesEq m n, s => H.opIo (.pbytesEq m n) s
  | .bytesLit w v, s => H.opIo (.bytesLit w v) s
  | .bytesCat m n, s => H.opIo (.bytesCat m n) s
  | .bytesCons b w, s => H.opIo (.bytesCons b w) s
  | .bytesWiden w d, s => H.opIo (.bytesWiden w d) s
  | .bytesTakeK w k, s => H.opIo (.bytesTakeK w k) s
  | .bytesTake w, s => H.opIo (.bytesTake w) s
  | .bytesDrop w, s => H.opIo (.bytesDrop w) s
  | .bytesLen w, s => H.opIo (.bytesLen w) s
  | .bytesEq m n, s => H.opIo (.bytesEq m n) s
  | .bytesLtOp m n, s => H.opIo (.bytesLtOp m n) s
  | .pbytesToBytes w, s => H.opIo (.pbytesToBytes w) s
  | .bytesToPbytes w, s => H.opIo (.bytesToPbytes w) s
  | .pu32Lit k, s => H.opIo (.pu32Lit k) s
  | .pu32OfNat, s => H.opIo .pu32OfNat s
  | .pu32ToNat, s => H.opIo .pu32ToNat s
  | .pu32Eq, s => H.opIo .pu32Eq s
  | .pu32ToU32, s => H.opIo .pu32ToU32 s
  | .u32ToPu32, s => H.opIo .u32ToPu32 s
  | .u8Lit v, s => H.opIo (.u8Lit v) s
  | .u8OfNat, s => H.opIo .u8OfNat s
  | .u8ToNat, s => H.opIo .u8ToNat s
  | .u8Eq, s => H.opIo .u8Eq s
  | .u8Lt, s => H.opIo .u8Lt s
  | .u32Lit v, s => H.opIo (.u32Lit v) s
  | .u32OfNat, s => H.opIo .u32OfNat s
  | .u32ToNat, s => H.opIo .u32ToNat s
  | .u32Eq, s => H.opIo .u32Eq s
  | .u32Lt, s => H.opIo .u32Lt s
  | .u32Add, s => H.opIo .u32Add s
  | .u32Sub, s => H.opIo .u32Sub s
  | .u32BeBytes, s => H.opIo .u32BeBytes s
  | .u64Lit v, s => H.opIo (.u64Lit v) s
  | .u64OfNat, s => H.opIo .u64OfNat s
  | .u64ToNat, s => H.opIo .u64ToNat s
  | .u64Eq, s => H.opIo .u64Eq s
  | .u64Lt, s => H.opIo .u64Lt s
  | .u64Add, s => H.opIo .u64Add s
  | .u64Sub, s => H.opIo .u64Sub s
  | .u64Trunc8, s => H.opIo .u64Trunc8 s
  | .finVal n, s => H.opIo (.finVal n) s
  | .finEq n, s => H.opIo (.finEq n) s
  | .bv128Eq, s => H.opIo .bv128Eq s
  | .bv256Lit v, s => H.opIo (.bv256Lit v) s
  | .bv256Eq, s => H.opIo .bv256Eq s
  | .bv256ToPbytes32, s => H.opIo .bv256ToPbytes32 s
  | .pbytesToBv256, s => H.opIo .pbytesToBv256 s
  | .bv256ToBytes32, s => H.opIo .bv256ToBytes32 s
  | .bytesToBv256, s => H.opIo .bytesToBv256 s
  | .bv512Lit v, s => H.opIo (.bv512Lit v) s
  | .bv512ToBytes64, s => H.opIo .bv512ToBytes64 s
  | .idKeyOfPbytes, s => H.opIo .idKeyOfPbytes s
  | .idKeySerialize, s => H.opIo .idKeySerialize s
  | .idKeyEq, s => H.opIo .idKeyEq s
  | .pkOfPbytes, s => H.opIo .pkOfPbytes s
  | .pkDeserialize, s => H.opIo .pkDeserialize s
  | .pkSerialize, s => H.opIo .pkSerialize s
  | .pkEq, s => H.opIo .pkEq s
  | .plainDefault, s => H.opIo .plainDefault s
  | .plainToBytes, s => H.opIo .plainToBytes s
  | .bytesToPlain, s => H.opIo .bytesToPlain s
  | .plainEq, s => H.opIo .plainEq s
  | .checkShortCiphertext, s => H.opIo .checkShortCiphertext s
  | .parsePreKeyWire, s => H.opIo .parsePreKeyWire s
  | .partneredInnerBytes, s => H.opIo .partneredInnerBytes s
  | .wireInnerBytes, s => H.opIo .wireInnerBytes s
  | .splitWhisperWire, s => H.opIo .splitWhisperWire s
  | .isValidSignalWire, s => H.opIo .isValidSignalWire s
  | .signalMsgParse, s => H.opIo .signalMsgParse s
  | .wrapWhisperWire, s => H.opIo .wrapWhisperWire s
  | .wrapPreKeyWire, s => H.opIo .wrapPreKeyWire s
  | .spqrParsePreamble, s => H.opIo .spqrParsePreamble s
  | .spqrAssembleMsg, s => H.opIo .spqrAssembleMsg s
  | .spqrStateSplit, s => H.opIo .spqrStateSplit s
  | .spqrStateJoin, s => H.opIo .spqrStateJoin s
  | .ghostStateSplit, s => H.opIo .ghostStateSplit s
  | .ghostStateJoin, s => H.opIo .ghostStateJoin s
  | .encodeSessionRecord, s => H.opIo .encodeSessionRecord s

@[expose] def e2ePureOpIo (ℓ : ℕ) (Pt : Type) :
    (p : CryptoVerification.E2E.Costed.E2EPureOp) →
      Shp (liftTy (Pt := Pt) (p.dom ℓ)) → ℕ :=
  e2ePureOpIoOf ℓ Pt (e2ePureHooksG ℓ Pt)

theorem e2ePureOpShpOf_eq {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (H : OpHooks (atomicPureOps ℓ Pt))
    (p : CryptoVerification.E2E.Costed.E2EPureOp)
    (s : Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inl p)))) :
    let p' := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp p
    let hdom : liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inl p)) =
        (atomicPureOps ℓ Pt).dom p' :=
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_dom (Pt := Pt)
        (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (.inl p)
    let hcod : liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).cod (.inl p)) =
        (atomicPureOps ℓ Pt).cod p' :=
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_cod (Pt := Pt)
        (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (.inl p)
    cast (congrArg Shp hcod.symm) (H.opShp p' (cast (congrArg Shp hdom) s)) =
      e2ePureOpShpOf ℓ Pt H p s := by
  cases p <;> rfl

theorem e2ePureOpIoOf_eq {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (H : OpHooks (atomicPureOps ℓ Pt))
    (p : CryptoVerification.E2E.Costed.E2EPureOp)
    (s : Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inl p)))) :
    let p' := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp p
    let hdom : liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inl p)) =
        (atomicPureOps ℓ Pt).dom p' :=
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_dom (Pt := Pt)
        (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (.inl p)
    H.opIo p' (cast (congrArg Shp hdom) s) = e2ePureOpIoOf ℓ Pt H p s := by
  cases p <;> rfl

theorem e2ePureOp_pred_cast {ℓ : ℕ} {Pt : Type}
    (C_pred : ∀ t : Ty (atomicSig ℓ Pt), Shp t → Prop)
    {t₁ t₂ : Ty (atomicSig ℓ Pt)} (h : t₂ = t₁) (sh : Shp t₂) :
    C_pred t₂ sh = C_pred t₁ (cast (congrArg Shp h) sh) := by
  cases h; rfl

theorem e2eOpEvalE2E_inl_of {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (H : OpHooks (atomicPureOps ℓ Pt))
    (C_pred : ∀ t : Ty (atomicSig ℓ Pt), Shp t → Prop)
    (F_pred : ℕ → Prop)
    (p : CryptoVerification.E2E.Costed.E2EPureOp)
    (s : Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inl p)))) :
    let p' := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp p
    let hdom : liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inl p)) =
        (atomicPureOps ℓ Pt).dom p' :=
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_dom (Pt := Pt)
        (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (.inl p)
    let hcod : liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).cod (.inl p)) =
        (atomicPureOps ℓ Pt).cod p' :=
      Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EOp_cod (Pt := Pt)
        (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (.inl p)
    let s' := cast (congrArg Shp hdom) s
    (cast (congrArg Shp hcod.symm) (H.opShp p' s'),
     C_pred ((atomicPureOps ℓ Pt).cod p') (H.opShp p' s') ∧ F_pred (H.opIo p' s')) =
    (e2ePureOpShpOf ℓ Pt H p s,
     C_pred (liftTy (Pt := Pt) (p.cod ℓ)) (e2ePureOpShpOf ℓ Pt H p s) ∧
       F_pred (e2ePureOpIoOf ℓ Pt H p s)) := by
  intro p' hdom hcod s'
  have h1 := e2ePureOpShpOf_eq H p s
  have h2 := e2ePureOpIoOf_eq H p s
  have h3 := e2ePureOp_pred_cast C_pred hcod.symm (H.opShp p' s')
  dsimp only at h1 h2
  exact Prod.ext h1 (congrArg₂ And
    (h3.trans (congrArg (C_pred (liftTy (Pt := Pt) (p.cod ℓ))) h1))
    (congrArg F_pred h2))

@[simp] theorem e2eOpEvalE2E_inl {w ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (p : CryptoVerification.E2E.Costed.E2EPureOp)
    (s : Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inl p)))) :
    e2eOpEvalE2E w ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inl p) s =
      (e2ePureOpShp ℓ Pt p s,
       Caps w (liftTy (Pt := Pt) (p.cod ℓ)) (e2ePureOpShp ℓ Pt p s) ∧
         Fits w (opFitsK * w * (e2ePureOpIo ℓ Pt p s + 1))) :=
  e2eOpEvalE2E_inl_of (e2ePureHooksG ℓ Pt) (Caps w) (fun k => Fits w (opFitsK * w * (k + 1))) p s

@[expose] def e2eCurveOpShp (ℓ : ℕ) (Pt : Type)
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (cc : CryptoVerification.E2E.Costed.E2ECurveCheckOp) →
      Shp (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eCurveCheckOps ℓ decT encT).cod cc))
  | .decEncCheck => ()
  | .checkRatchetKeyOnCurve => ()

@[simp] theorem e2eOpEvalE2E_curve {w ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (cc : CryptoVerification.E2E.Costed.E2ECurveCheckOp)
    (s : Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inr (.inl cc))))) :
    e2eOpEvalE2E w ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inl cc)) s =
      (e2eCurveOpShp ℓ Pt (decT := decT) (encT := encT) cc, True) := by
  cases cc <;> exact Prod.ext rfl (propext ⟨fun _ => trivial, fun _ => rfl⟩)

@[expose] def e2eCryptoOpShp (ℓ : ℕ) (Pt : Type) {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (c : CryptoVerification.E2E.Costed.E2ECryptoOp) →
      Shp (liftTy (Pt := Pt) (c.cod ℓ))
  | .x25519 | .x25519Base | .pow8 => (1, 9 * 32 + 1)
  | .isCanonical | .sigVerify | .signalMsgVerifyMac => ()
  | .sigSign => (1, 9 * 64 + 1)
  | .kemKeyGen => ((1, 9 * 1568 + 1), (1, 9 * 3168 + 1))
  | .kemEncaps => ((1, 9 * 32 + 1), (1, 9 * 1568 + 1))
  | .kemDecaps => (1, 9 * 32 + 1)
  | .hkdfDerive96 => ((1, 9 * 32 + 1), ((1, 9 * 32 + 1), (1, 9 * 32 + 1)))
  | .sessionKeyPairGen => ((2, 256), (1, 256))
  | .sessionRootCreateChain => ((1, 256), (1, 256))
  | .chainStep => (((1, 256), (1, 32)), (1, 256))
  | .deriveMsgKeys => ((1, 256), ((1, 256), ((1, 128), (1, 32))))
  | .aes256CbcEnc => (ℓ + 150, 9 * ℓ + 1024)
  | .aes256CbcDec => (ℓ / 32 + 1, 8 * ℓ)
  | .signalMsgEncode => (2 * ℓ + 950, 18 * ℓ + 8192)
  | .spqrV1InitOp => (228, 2 ^ 16)
  | .spqrNegotiateInit =>
      ofCapTight ℓ
        (e2eOpGuardCap ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr (.inr (.inl .spqrNegotiateInit)))))
        0 (AtomicSpqrKemOp.cod ℓ Pt .spqrNegotiateInit)
  | .spqrBraidSend =>
      ofCapTight ℓ
        (e2eOpGuardCap ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr (.inr (.inl .spqrBraidSend)))))
        0 (AtomicSpqrKemOp.cod ℓ Pt .spqrBraidSend)
  | .spqrBraidRecv =>
      ofCapTight ℓ
        (e2eOpGuardCap ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr (.inr (.inl .spqrBraidRecv)))))
        0 (AtomicSpqrKemOp.cod ℓ Pt .spqrBraidRecv)
  | .spqrChainFromVn =>
      ofCapTight ℓ
        (e2eOpGuardCap ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr (.inr (.inl .spqrChainFromVn)))))
        0 (AtomicSpqrKemOp.cod ℓ Pt .spqrChainFromVn)
  | .spqrChainAddEpoch =>
      ofCapTight ℓ
        (e2eOpGuardCap ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr (.inr (.inl .spqrChainAddEpoch)))))
        0 (AtomicSpqrKemOp.cod ℓ Pt .spqrChainAddEpoch)
  | .spqrChainNextKey =>
      ofCapTight ℓ
        (e2eOpGuardCap ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (.inr (.inr (.inr (.inl .spqrChainNextKey)))))
        0 (AtomicSpqrKemOp.cod ℓ Pt .spqrChainNextKey)

@[simp] theorem e2eOpEvalE2E_crypto {w ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (c : CryptoVerification.E2E.Costed.E2ECryptoOp)
    (s : Shp (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inr (.inr c))))) :
    e2eOpEvalE2E w ℓ (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr c)) s =
      (e2eCryptoOpShp ℓ Pt (P := P) (C := C) (K := K) (decT := decT) (encT := encT) c, True) := by
  cases c <;> exact Prod.ext rfl (propext ⟨fun _ => trivial, fun _ => rfl⟩)

@[expose] def capsLinear {ℓ : ℕ} {Pt : Type} (linCap : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop
  | .base .ghostSt, s => (show ℕ × ℕ from s).2 ≤ 2 ^ 25
  | .base _, s => (show ℕ × ℕ from s).2 ≤ linCap
  | .unit, _ | .bool, _ => True
  | .nat, s => s ≤ linCap
  | .opt t, s | .tbl t, s => capsLinear linCap t s
  | .prod t u, s | .sum t u, s => capsLinear linCap t s.1 ∧ capsLinear linCap u s.2
  | .list t, s => s.1 ≤ linCap ∧ capsLinear linCap t s.2

theorem caps_of_capsLinear {ℓ w linCap : ℕ} {Pt : Type}
    (h25 : Fits w (2 ^ 25)) (hlin : ∀ x, x ≤ linCap → Fits w x) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t), capsLinear linCap t s → Caps w t s
  | .base .ghostSt, _, hc => Nat.lt_of_le_of_lt hc h25
  | .base bs, s, hc => by
      cases bs with
      | ghostSt => exact Nat.lt_of_le_of_lt hc h25
      | _ => exact hlin s.2 hc
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, s, hc => hlin s hc
  | .opt t, s, hc | .tbl t, s, hc => caps_of_capsLinear h25 hlin t s hc
  | .prod t u, s, hc | .sum t u, s, hc =>
      ⟨caps_of_capsLinear h25 hlin t s.1 hc.1, caps_of_capsLinear h25 hlin u s.2 hc.2⟩
  | .list t, s, hc => ⟨hlin s.1 hc.1, caps_of_capsLinear h25 hlin t s.2 hc.2⟩

@[expose] def natInputsLe {ℓ : ℕ} {Pt : Type} (linCap : ℕ) :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop
  | .nat, s => s ≤ linCap
  | .base _, _ | .unit, _ | .bool, _ => True
  | .opt t, s | .tbl t, s => natInputsLe linCap t s
  | .prod t u, s | .sum t u, s => natInputsLe linCap t s.1 ∧ natInputsLe linCap u s.2
  | .list t, s => natInputsLe linCap t s.2

@[expose] def fitBLin {ℓ : ℕ} {Pt : Type} :
    (t : Ty (atomicSig ℓ Pt)) → Shp t → ℕ
  | .base _, a => a.1
  | .unit, _ | .bool, _ => 0
  | .nat, _ => 192
  | .opt t, a | .tbl t, a => fitBLin t a
  | .prod t u, a | .sum t u, a => max (fitBLin t a.1) (fitBLin u a.2)
  | .list t, a => max a.1 (fitBLin t a.2)

theorem fitB_le_fitBLin {ℓ linCap : ℕ} {Pt : Type}
    (h192 : linCap < 2 ^ 192) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t), natInputsLe linCap t s → fitB t s ≤ fitBLin t s
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => le_rfl
  | .nat, s, hs => by
      dsimp only [fitB, fitBLin]
      rcases Nat.eq_zero_or_pos s with rfl | hp
      · decide
      · unfold bits
        exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).2
          (lt_of_le_of_lt hs h192))
  | .opt t, s, hs | .tbl t, s, hs => fitB_le_fitBLin h192 t s hs
  | .prod t u, s, hs | .sum t u, s, hs =>
      max_le_max (fitB_le_fitBLin h192 t s.1 hs.1) (fitB_le_fitBLin h192 u s.2 hs.2)
  | .list t, s, hs => max_le_max le_rfl (fitB_le_fitBLin h192 t s.2 hs)

theorem fitB_cast {S₀ : Sig} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (s : Shp t₁) :
    fitB t₂ (cast (congrArg Shp h) s) = fitB t₁ s := by
  cases h; rfl

@[expose] def e2ePureIoLin (ℓ : ℕ) (Pt : Type) :
    (p : CryptoVerification.E2E.Costed.E2EPureOp) →
      Shp (liftTy (Pt := Pt) (p.dom ℓ)) → ℕ
  | .ghostStateSplit, s =>
      let sb : ℕ × ℕ := s
      if decide (sb.2 ≤ 2 ^ 25 ∧ sb.1 - 2 ^ 20 ≤ 2 ^ 191) then 2 ^ 22 else 2 ^ 193
  | .ghostStateJoin, s =>
      if ghostJoinShpOk s then 2 ^ 20 else 2 ^ 193
  | .encodeSessionRecord, _ => 2 ^ 193
  | .spqrStateSplit, s =>
      let domT := _root_.ReductionDsl.AtomicPureOp.dom ℓ Pt .spqrStateSplit
      let codT := _root_.ReductionDsl.AtomicPureOp.cod ℓ Pt .spqrStateSplit
      let B := (show ℕ × ℕ from s).1 + _root_.ReductionDsl.AtomicPureOp.cost ℓ .spqrStateSplit + 1
      (domT.ioCoef _root_.ReductionDsl.atomicIoCoef +
        codT.ioCoef _root_.ReductionDsl.atomicIoCoef) * B ^ 2
  | .spqrStateJoin, s =>
      let domT := _root_.ReductionDsl.AtomicPureOp.dom ℓ Pt .spqrStateJoin
      let codT := _root_.ReductionDsl.AtomicPureOp.cod ℓ Pt .spqrStateJoin
      let B := fitBLin domT s + _root_.ReductionDsl.AtomicPureOp.cost ℓ .spqrStateJoin + 1
      (domT.ioCoef _root_.ReductionDsl.atomicIoCoef +
        codT.ioCoef _root_.ReductionDsl.atomicIoCoef) * B ^ 2
  | p, s =>
      let p' := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp p
      let domT := _root_.ReductionDsl.AtomicPureOp.dom ℓ Pt p'
      let codT := _root_.ReductionDsl.AtomicPureOp.cod ℓ Pt p'
      let B := fitBLin (liftTy (Pt := Pt) (p.dom ℓ)) s +
        _root_.ReductionDsl.AtomicPureOp.cost ℓ p' + 1
      (domT.ioCoef _root_.ReductionDsl.atomicIoCoef +
        codT.ioCoef _root_.ReductionDsl.atomicIoCoef) * B

theorem e2ePureOp_nonSpecial_deg1 (ℓ : ℕ) (Pt : Type)
    (p : CryptoVerification.E2E.Costed.E2EPureOp)
    (h1 : p ≠ .ghostStateSplit) (h2 : p ≠ .ghostStateJoin) (h3 : p ≠ .encodeSessionRecord)
    (h4 : p ≠ .spqrStateSplit) (h5 : p ≠ .spqrStateJoin) :
    let p' := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp p
    ((atomicPureOps ℓ Pt).dom p').ioDeg _root_.ReductionDsl.atomicIoDeg ≤ 1 ∧
      ((atomicPureOps ℓ Pt).cod p').ioDeg _root_.ReductionDsl.atomicIoDeg ≤ 1 := by
  cases p <;> first
    | exact False.elim (h1 rfl)
    | exact False.elim (h2 rfl)
    | exact False.elim (h3 rfl)
    | exact False.elim (h4 rfl)
    | exact False.elim (h5 rfl)
    | (dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp,
        atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
        _root_.ReductionDsl.Ty.ioDeg, _root_.ReductionDsl.atomicIoDeg,
        CryptoVerification.E2E.Costed.hdrT, CryptoVerification.E2E.Costed.signalParsedT,
        PB, B, PU32, U8, U32, U64, BV128, BV256, BV512, IdKey, PK,
        _root_.ReductionDsl.PlainT, _root_.ReductionDsl.FinT]; omega)

set_option linter.unusedSimpArgs false in
theorem e2ePureOpIo_le_lin {ℓ linCap : ℕ} {Pt : Type}
    (h192 : linCap < 2 ^ 192)
    (p : CryptoVerification.E2E.Costed.E2EPureOp)
    (s : Shp (liftTy (Pt := Pt) (p.dom ℓ)))
    (hnat : natInputsLe linCap (liftTy (Pt := Pt) (p.dom ℓ)) s) :
    e2ePureOpIo ℓ Pt p s ≤ e2ePureIoLin ℓ Pt p s := by
  have hPoly := _root_.ReductionDsl.atomicSig_ioPoly ℓ Pt
  by_cases h1 : p = .ghostStateSplit
  · subst h1; exact le_rfl
  · by_cases h2 : p = .ghostStateJoin
    · subst h2; exact le_rfl
    · by_cases h3 : p = .encodeSessionRecord
      · subst h3; exact le_rfl
      · by_cases h4 : p = .spqrStateSplit
        · subst h4
          rcases s with ⟨sb, se⟩
          simp only [e2ePureOpIo, e2ePureOpIoOf, e2ePureIoLin, e2ePureHooksG, outerPureHooks,
            Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
            Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride, isOuterPureExtra,
            overrideHooks, genOpHooks, fitB, Bool.false_eq_true, ite_true, ite_false]
          have hd : ((atomicPureOps ℓ Pt).dom .spqrStateSplit).ioDeg _root_.ReductionDsl.atomicIoDeg ≤ 2 := by
            dsimp only [atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
              _root_.ReductionDsl.Ty.ioDeg, _root_.ReductionDsl.atomicIoDeg, B]; omega
          have hc : ((atomicPureOps ℓ Pt).cod .spqrStateSplit).ioDeg _root_.ReductionDsl.atomicIoDeg ≤ 2 := by
            dsimp only [atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod,
              _root_.ReductionDsl.spqrStatePartsT, _root_.ReductionDsl.spqrVnT,
              _root_.ReductionDsl.spqrChainT, _root_.ReductionDsl.spqrEpochLinkT,
              _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT,
              _root_.ReductionDsl.spqrParamsT, _root_.ReductionDsl.Ty.ioDeg,
              _root_.ReductionDsl.atomicIoDeg, B, U32, U64, BV256]; omega
          have a := _root_.ReductionDsl.Ty.ioCap_le_of_deg hPoly hd sb
          have b := _root_.ReductionDsl.Ty.ioCap_le_of_deg hPoly hc
            (sb + (atomicPureOps ℓ Pt).cost .spqrStateSplit)
          have hp : (sb + 1) ^ 2 ≤
              (sb + (atomicPureOps ℓ Pt).cost .spqrStateSplit + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          have hm := Nat.mul_le_mul_left
            (((atomicPureOps ℓ Pt).dom .spqrStateSplit).ioCoef _root_.ReductionDsl.atomicIoCoef) hp
          rw [Nat.add_mul]
          dsimp only [atomicPureOps] at a b hm ⊢
          omega
        · by_cases h5 : p = .spqrStateJoin
          · subst h5
            have hB := fitB_le_fitBLin h192 _ s hnat
            simp only [e2ePureOpIo, e2ePureOpIoOf, e2ePureIoLin, e2ePureHooksG, outerPureHooks,
              Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
              Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride, isOuterPureExtra,
              overrideHooks, genOpHooks, Bool.false_eq_true, ite_true, ite_false]
            have hd : ((atomicPureOps ℓ Pt).dom .spqrStateJoin).ioDeg _root_.ReductionDsl.atomicIoDeg ≤ 2 := by
              dsimp only [atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom,
                _root_.ReductionDsl.spqrStatePartsT, _root_.ReductionDsl.spqrVnT,
                _root_.ReductionDsl.spqrChainT, _root_.ReductionDsl.spqrEpochLinkT,
                _root_.ReductionDsl.spqrDirT, _root_.ReductionDsl.spqrPrevEntryT,
                _root_.ReductionDsl.spqrParamsT, _root_.ReductionDsl.Ty.ioDeg,
                _root_.ReductionDsl.atomicIoDeg, B, U32, U64, BV256]; omega
            have hc : ((atomicPureOps ℓ Pt).cod .spqrStateJoin).ioDeg _root_.ReductionDsl.atomicIoDeg ≤ 2 := by
              dsimp only [atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod,
                _root_.ReductionDsl.Ty.ioDeg, _root_.ReductionDsl.atomicIoDeg, B]; omega
            have a := _root_.ReductionDsl.Ty.ioCap_le_of_deg hPoly hd (fitB _ s)
            have b := _root_.ReductionDsl.Ty.ioCap_le_of_deg hPoly hc
              (fitB _ s + (atomicPureOps ℓ Pt).cost .spqrStateJoin)
            have hp1 : (fitB _ s + 1) ^ 2 ≤
                (fitBLin _ s + (atomicPureOps ℓ Pt).cost .spqrStateJoin + 1) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have hp2 : (fitB _ s + (atomicPureOps ℓ Pt).cost .spqrStateJoin + 1) ^ 2 ≤
                (fitBLin _ s + (atomicPureOps ℓ Pt).cost .spqrStateJoin + 1) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have hm1 := Nat.mul_le_mul_left
              (((atomicPureOps ℓ Pt).dom .spqrStateJoin).ioCoef _root_.ReductionDsl.atomicIoCoef) hp1
            have hm2 := Nat.mul_le_mul_left
              (((atomicPureOps ℓ Pt).cod .spqrStateJoin).ioCoef _root_.ReductionDsl.atomicIoCoef) hp2
            have hFitEq :
                fitB (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.E2EPureOp.spqrStateJoin.dom ℓ)) s =
                  fitB ((atomicPureOps ℓ Pt).dom .spqrStateJoin) s := rfl
            have hFitLinEq :
                fitBLin (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.E2EPureOp.spqrStateJoin.dom ℓ)) s =
                  fitBLin ((atomicPureOps ℓ Pt).dom .spqrStateJoin) s := rfl
            rw [Nat.add_mul]
            rw [hFitEq] at a b hm1 hm2
            rw [hFitLinEq] at hm1 hm2
            dsimp only [atomicPureOps] at a b hm1 hm2 ⊢
            omega
          · obtain ⟨hd, hc⟩ := e2ePureOp_nonSpecial_deg1 ℓ Pt p h1 h2 h3 h4 h5
            have hB := fitB_le_fitBLin h192 _ s hnat
            set p' := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftPureOp p
            have hdomEq : liftTy (Pt := Pt) (p.dom ℓ) =
                (atomicPureOps ℓ Pt).dom p' := by cases p <;> rfl
            have hIoEq : e2ePureOpIo ℓ Pt p s =
                ((atomicPureOps ℓ Pt).dom p').ioCap (fitB _ (cast (congrArg Shp hdomEq) s)) +
                  ((atomicPureOps ℓ Pt).cod p').ioCap
                    (fitB _ (cast (congrArg Shp hdomEq) s) + (atomicPureOps ℓ Pt).cost p') := by
              cases p <;> first
                | exact False.elim (h1 rfl)
                | exact False.elim (h2 rfl)
                | exact False.elim (h3 rfl)
                | exact False.elim (h4 rfl)
                | exact False.elim (h5 rfl)
                | rfl
            have hFitEq : fitB _ (cast (congrArg Shp hdomEq) s) = fitB _ s := fitB_cast hdomEq s
            have hLinEq : e2ePureIoLin ℓ Pt p s =
                (((atomicPureOps ℓ Pt).dom p').ioCoef _root_.ReductionDsl.atomicIoCoef +
                  ((atomicPureOps ℓ Pt).cod p').ioCoef _root_.ReductionDsl.atomicIoCoef) *
                  (fitBLin _ s + (atomicPureOps ℓ Pt).cost p' + 1) := by
              cases p <;> first
                | exact False.elim (h1 rfl)
                | exact False.elim (h2 rfl)
                | exact False.elim (h3 rfl)
                | exact False.elim (h4 rfl)
                | exact False.elim (h5 rfl)
                | rfl
            rw [hIoEq, hFitEq, hLinEq, Nat.add_mul]
            have a : ((atomicPureOps ℓ Pt).dom p').ioCap (fitB _ s) ≤
                (((atomicPureOps ℓ Pt).dom p').ioCoef _root_.ReductionDsl.atomicIoCoef) *
                  (fitB _ s + 1) ^ 1 :=
              _root_.ReductionDsl.Ty.ioCap_le_of_deg hPoly hd (fitB _ s)
            have b : ((atomicPureOps ℓ Pt).cod p').ioCap (fitB _ s + (atomicPureOps ℓ Pt).cost p') ≤
                (((atomicPureOps ℓ Pt).cod p').ioCoef _root_.ReductionDsl.atomicIoCoef) *
                  (fitB _ s + (atomicPureOps ℓ Pt).cost p' + 1) ^ 1 :=
              _root_.ReductionDsl.Ty.ioCap_le_of_deg hPoly hc
                (fitB _ s + (atomicPureOps ℓ Pt).cost p')
            simp only [Nat.pow_one] at a b
            have hm1 := Nat.mul_le_mul_left
              (((atomicPureOps ℓ Pt).dom p').ioCoef _root_.ReductionDsl.atomicIoCoef)
              (show fitB _ s + 1 ≤ fitBLin _ s + (atomicPureOps ℓ Pt).cost p' + 1 by omega)
            have hm2 := Nat.mul_le_mul_left
              (((atomicPureOps ℓ Pt).cod p').ioCoef _root_.ReductionDsl.atomicIoCoef)
              (show fitB _ s + (atomicPureOps ℓ Pt).cost p' + 1 ≤
                fitBLin _ s + (atomicPureOps ℓ Pt).cost p' + 1 by omega)
            dsimp only [atomicPureOps] at a b hm1 hm2 ⊢
            omega

@[expose] def loopShpPure {S₀ : Sig} (u : Ty S₀) (B : Shp u → Shp u) (z : Shp u) (m : ℕ) : Shp u :=
  Shp.addMul u (Shp.max u z (B z)) m (Shp.sub u (B (Shp.max u z (B z))) (Shp.max u z (B z)))

theorem loopShp_eq_loopShpPure {S₀ : Sig} (u : Ty S₀)
    (B : Shp u → Shp u × Prop) (Bp : Shp u → Shp u)
    (hB : ∀ s, (B s).1 = Bp s) (z : Shp u) (m : ℕ) :
    loopShp u B z m = loopShpPure u Bp z m := by
  dsimp only [loopShp, loopShpPure]
  simp only [hB]

@[expose] def aExprShp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t →
      Shp (liftTy (Pt := Pt) t)
  | _, _, ε, .var v =>
      ε.get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar v)
  | _, _, _, .unit | _, _, _, .bool _ => ()
  | _, _, _, .nat n => n
  | _, _, ε, .add a b => aExprShp ℓ MP ε a + aExprShp ℓ MP ε b
  | _, _, ε, .sub a _ => aExprShp ℓ MP ε a
  | _, _, ε, .divK k a => aExprShp ℓ MP ε a / k
  | _, _, ε, .modK k a =>
      let ra := aExprShp ℓ MP ε a
      if k = 0 then ra else min ra (k - 1)
  | _, _, ε, .mulK k a => k * aExprShp ℓ MP ε a
  | _, _, _, .lt _ _ | _, _, _, .eqN _ _ | _, _, _, .not _ | _, _, _, .and _ _ => ()
  | _, t, ε, .ite _ a b => Shp.max (liftTy (Pt := Pt) t) (aExprShp ℓ MP ε a) (aExprShp ℓ MP ε b)
  | _, _, ε, .pair a b => (aExprShp ℓ MP ε a, aExprShp ℓ MP ε b)
  | _, _, ε, .fst a => (aExprShp ℓ MP ε a).1
  | _, _, ε, .snd a => (aExprShp ℓ MP ε a).2
  | _, .sum _ u, ε, .inl a => (aExprShp ℓ MP ε a, Shp.zero (liftTy (Pt := Pt) u))
  | _, .sum t _, ε, .inr a => (Shp.zero (liftTy (Pt := Pt) t), aExprShp ℓ MP ε a)
  | _, .opt t, _, .none => Shp.zero (liftTy (Pt := Pt) t)
  | _, .opt t, ε, .some a => show Shp (liftTy (Pt := Pt) t) from aExprShp ℓ MP ε a
  | Γ, u, ε, .caseOpt (t := t) e n s =>
      let re := aExprShp ℓ MP ε e
      Shp.max (liftTy (Pt := Pt) u) (aExprShp ℓ MP ε n)
        (aExprShp ℓ MP (Γ := t :: Γ) (.cons (show Shp (liftTy (Pt := Pt) t) from re) ε) s)
  | Γ, v, ε, .caseSum (t := t) (u := u) e l r =>
      let re := aExprShp ℓ MP ε e
      Shp.max (liftTy (Pt := Pt) v)
        (aExprShp ℓ MP (Γ := t :: Γ) (.cons re.1 ε) l)
        (aExprShp ℓ MP (Γ := u :: Γ) (.cons re.2 ε) r)
  | Γ, _, ε, .letE (t := t) e b =>
      aExprShp ℓ MP (Γ := t :: Γ) (.cons (aExprShp ℓ MP ε e) ε) b
  | _, _, ε, .op (Sum.inl p) a =>
      e2ePureOpShp ℓ Pt p (aExprShp ℓ MP ε a)
  | _, _, _, .op (Sum.inr (Sum.inl cc)) _ =>
      e2eCurveOpShp ℓ Pt (decT := MP.sp.decT) (encT := MP.sp.encT) cc
  | _, _, _, .op (Sum.inr (Sum.inr c)) _ =>
      e2eCryptoOpShp ℓ Pt (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) c
  | _, .list t, _, .nil => ((0 : ℕ), Shp.zero (liftTy (Pt := Pt) t))
  | _, .list t, ε, .cons a b =>
      let rb := aExprShp ℓ MP ε b
      ((rb.1 + 1 : ℕ), Shp.max (liftTy (Pt := Pt) t) (aExprShp ℓ MP ε a) rb.2)
  | _, _, ε, .len a => (aExprShp ℓ MP ε a).1
  | _, _, ε, .take a b =>
      let rb := aExprShp ℓ MP ε b
      ((min (aExprShp ℓ MP ε a) rb.1 : ℕ), rb.2)
  | _, .list t, ε, .appendL K a b =>
      let ra := aExprShp ℓ MP ε a; let rb := aExprShp ℓ MP ε b
      ((min K (ra.1 + rb.1) : ℕ), Shp.max (liftTy (Pt := Pt) t) ra.2 rb.2)
  | _, .opt _, ε, .findB _ l _ => (aExprShp ℓ MP ε l).2
  | _, _, _, .anyB _ _ _ => ()
  | Γ, _, ε, .mapB (t := t) K l f =>
      let rl := aExprShp ℓ MP ε l
      ((min K rl.1 : ℕ), aExprShp ℓ MP (Γ := t :: Γ) (.cons rl.2 ε) f)
  | Γ, u, ε, .foldrB (t := t) K l z f =>
      let rl := aExprShp ℓ MP ε l; let rz := aExprShp ℓ MP ε z
      loopShpPure (liftTy (Pt := Pt) u)
        (fun s => aExprShp ℓ MP (Γ := t :: u :: Γ) (.cons rl.2 (.cons s ε)) f)
        rz (min K rl.1)
  | _, .tbl t, ε, .tconst a => show Shp (.tbl (liftTy (Pt := Pt) t)) from aExprShp ℓ MP ε a
  | _, t, ε, .tget m _ =>
      show Shp (liftTy (Pt := Pt) t) from aExprShp ℓ MP (t := .tbl t) ε m
  | _, .tbl t, ε, .tset m _ a =>
      show Shp (.tbl (liftTy (Pt := Pt) t)) from
        Shp.max (liftTy (Pt := Pt) t)
          (show Shp (liftTy (Pt := Pt) t) from aExprShp ℓ MP (t := .tbl t) ε m)
          (aExprShp ℓ MP ε a)

theorem aExprE2E_fst (w ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (ε : AEnv (liftCtx (Pt := Pt) Γ))
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      (aExprE2E w ℓ MP ε e).1 = aExprShp ℓ MP ε e := by
  intro Γ t ε e
  induction e with
  | op o a iha =>
      rcases o with p | cc | c
      · dsimp only [aExprE2E, aExprShp]; rw [e2eOpEvalE2E_inl, iha ε]; rfl
      · dsimp only [aExprE2E, aExprShp]; rw [e2eOpEvalE2E_curve]
      · dsimp only [aExprE2E, aExprShp]; rw [e2eOpEvalE2E_crypto]
  | foldrB K l z f ihl ihz ihf =>
      dsimp only [aExprE2E, aExprShp]
      rw [ihl ε, ihz ε]
      exact loopShp_eq_loopShpPure _ _ _ (fun s => ihf (.cons _ (.cons s ε))) _ _
  | _ => simp only [aExprE2E, aExprShp, *]

@[expose] def e2ePureOpLinOk (ℓ linCap ioLinCap : ℕ) (Pt : Type) :
    (p : CryptoVerification.E2E.Costed.E2EPureOp) →
      Shp (liftTy (Pt := Pt) (p.dom ℓ)) → Prop
  | .u64ToNat, s =>
      e2ePureIoLin ℓ Pt .u64ToNat s ≤ ioLinCap
  | p, s =>
      natInputsLe linCap (liftTy (Pt := Pt) (p.dom ℓ)) s ∧
        capsLinear linCap (liftTy (Pt := Pt) (p.cod ℓ)) (e2ePureOpShp ℓ Pt p s) ∧
        e2ePureIoLin ℓ Pt p s ≤ ioLinCap

@[expose] def aExprLin (w ℓ linCap ioLinCap : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t → Prop
  | _, _, _, .var _ | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .none | _, _, _, .nil => True
  | _, _, _, .nat n => n ≤ linCap
  | _, _, ε, .add a b =>
      aExprLin w ℓ linCap ioLinCap MP ε a ∧ aExprLin w ℓ linCap ioLinCap MP ε b ∧
        aExprShp ℓ MP ε a + aExprShp ℓ MP ε b ≤ linCap
  | _, _, ε, .sub a b | _, _, ε, .lt a b | _, _, ε, .eqN a b
  | _, _, ε, .and a b | _, _, ε, .pair a b | _, _, ε, .take a b | _, _, ε, .tget a b =>
      aExprLin w ℓ linCap ioLinCap MP ε a ∧ aExprLin w ℓ linCap ioLinCap MP ε b
  | _, _, ε, .mulK k a =>
      k ≤ linCap ∧ aExprLin w ℓ linCap ioLinCap MP ε a ∧ k * aExprShp ℓ MP ε a ≤ linCap
  | _, _, ε, .divK k a | _, _, ε, .modK k a =>
      k ≤ linCap ∧ aExprLin w ℓ linCap ioLinCap MP ε a
  | _, _, ε, .not a | _, _, ε, .fst a | _, _, ε, .snd a | _, _, ε, .inl a
  | _, _, ε, .inr a | _, _, ε, .some a | _, _, ε, .len a | _, _, ε, .tconst a =>
      aExprLin w ℓ linCap ioLinCap MP ε a
  | _, _, ε, .ite c a b | _, _, ε, .tset c a b =>
      aExprLin w ℓ linCap ioLinCap MP ε c ∧
        aExprLin w ℓ linCap ioLinCap MP ε a ∧ aExprLin w ℓ linCap ioLinCap MP ε b
  | Γ, _, ε, .caseOpt (t := t) e n s =>
      let re := aExprShp ℓ MP ε e
      aExprLin w ℓ linCap ioLinCap MP ε e ∧ aExprLin w ℓ linCap ioLinCap MP ε n ∧
        aExprLin w ℓ linCap ioLinCap MP (Γ := t :: Γ) (.cons (show Shp (liftTy (Pt := Pt) t) from re) ε) s
  | Γ, _, ε, .caseSum (t := t) (u := u) e l r =>
      let re := aExprShp ℓ MP ε e
      aExprLin w ℓ linCap ioLinCap MP ε e ∧
        aExprLin w ℓ linCap ioLinCap MP (Γ := t :: Γ) (.cons re.1 ε) l ∧
        aExprLin w ℓ linCap ioLinCap MP (Γ := u :: Γ) (.cons re.2 ε) r
  | Γ, _, ε, .letE (t := t) e b =>
      let re := aExprShp ℓ MP ε e
      aExprLin w ℓ linCap ioLinCap MP ε e ∧
        aExprLin w ℓ linCap ioLinCap MP (Γ := t :: Γ) (.cons re ε) b
  | _, _, ε, .op (Sum.inl p) a =>
      aExprLin w ℓ linCap ioLinCap MP ε a ∧
        e2ePureOpLinOk ℓ linCap ioLinCap Pt p (aExprShp ℓ MP ε a)
  | _, _, ε, .op (Sum.inr _) a => aExprLin w ℓ linCap ioLinCap MP ε a
  | _, _, ε, .cons a b =>
      aExprLin w ℓ linCap ioLinCap MP ε a ∧ aExprLin w ℓ linCap ioLinCap MP ε b ∧
        (aExprShp ℓ MP ε b).1 + 1 ≤ linCap
  | _, _, ε, .appendL K a b =>
      K ≤ linCap ∧ aExprLin w ℓ linCap ioLinCap MP ε a ∧ aExprLin w ℓ linCap ioLinCap MP ε b
  | Γ, _, ε, .findB (t := t) K l p | Γ, _, ε, .anyB (t := t) K l p | Γ, _, ε, .mapB (t := t) K l p =>
      let rl := aExprShp ℓ MP ε l
      K ≤ linCap ∧ aExprLin w ℓ linCap ioLinCap MP ε l ∧
        aExprLin w ℓ linCap ioLinCap MP (Γ := t :: Γ) (.cons rl.2 ε) p
  | _, _, ε, .foldrB K l z f => (aExprE2E w ℓ MP ε (.foldrB K l z f)).2

theorem PrefixHeadroom.aExprE2E_of_lin {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (ε : AEnv (liftCtx (Pt := Pt) Γ))
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      aExprLin w ℓ H.linCap H.ioLinCap MP ε e → (aExprE2E w ℓ MP ε e).2 := by
  have h25 : Fits w (2 ^ 25) := H.fits_const (by decide)
  have h192 : H.linCap < 2 ^ 192 :=
    lt_of_lt_of_le (H.fits_linear le_rfl) (Nat.pow_le_pow_right (by decide) H.hw192)
  intro Γ t ε e hlin
  induction e with
  | var _ | unit | bool _ | none | nil => exact trivial
  | nat k => exact H.fits_linear hlin
  | add a b iha ihb =>
      dsimp only [aExprE2E]
      rw [aExprE2E_fst, aExprE2E_fst]
      exact ⟨iha ε hlin.1, ihb ε hlin.2.1, H.fits_linear hlin.2.2⟩
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      exact ⟨iha ε hlin.1, ihb ε hlin.2⟩
  | mulK k a iha =>
      dsimp only [aExprE2E]
      rw [aExprE2E_fst]
      exact ⟨H.fits_linear hlin.1, iha ε hlin.2.1, H.fits_linear hlin.2.2⟩
  | divK k a iha | modK k a iha => exact ⟨H.fits_linear hlin.1, iha ε hlin.2⟩
  | not a iha | fst a iha | snd a iha | inl a iha
  | inr a iha | some a iha | len a iha | tconst a iha => exact iha ε hlin
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      exact ⟨ihc ε hlin.1, iha ε hlin.2.1, ihb ε hlin.2.2⟩
  | caseOpt e nb sb ihe ihn ihs =>
      dsimp only [aExprE2E]
      rw [aExprE2E_fst]
      exact ⟨ihe ε hlin.1, ihn ε hlin.2.1, ihs _ hlin.2.2⟩
  | caseSum e l r ihe ihl ihr =>
      dsimp only [aExprE2E]
      rw [aExprE2E_fst]
      exact ⟨ihe ε hlin.1, ihl _ hlin.2.1, ihr _ hlin.2.2⟩
  | letE e body ihe ihb =>
      dsimp only [aExprE2E]
      rw [aExprE2E_fst]
      exact ⟨ihe ε hlin.1, ihb _ hlin.2⟩
  | op o a iha =>
      rcases o with p | cc | c
      · dsimp only [aExprE2E]
        rw [e2eOpEvalE2E_inl, aExprE2E_fst]
        refine ⟨iha ε hlin.1, ?_⟩
        by_cases hu : p = .u64ToNat
        · subst hu
          have hio := (e2ePureOpIo_le_lin h192 .u64ToNat (aExprShp ℓ MP ε a) trivial).trans hlin.2
          exact ⟨H.fits_const (by decide : 2 ^ 64 - 1 < 2 ^ 64), H.fits_opIo hio⟩
        · have hp : natInputsLe H.linCap _ (aExprShp ℓ MP ε a) ∧
              capsLinear H.linCap _ (e2ePureOpShp ℓ Pt p (aExprShp ℓ MP ε a)) ∧
              e2ePureIoLin ℓ Pt p (aExprShp ℓ MP ε a) ≤ H.ioLinCap := by
            cases p <;> first | exact False.elim (hu rfl) | exact hlin.2
          exact ⟨caps_of_capsLinear h25 (fun _ hx => H.fits_linear hx) _ _ hp.2.1,
            H.fits_opIo ((e2ePureOpIo_le_lin h192 p _ hp.1).trans hp.2.2)⟩
      · dsimp only [aExprE2E]; rw [e2eOpEvalE2E_curve]; exact ⟨iha ε hlin, trivial⟩
      · dsimp only [aExprE2E]; rw [e2eOpEvalE2E_crypto]; exact ⟨iha ε hlin, trivial⟩
  | cons a b iha ihb =>
      dsimp only [aExprE2E]
      rw [aExprE2E_fst]
      exact ⟨iha ε hlin.1, ihb ε hlin.2.1, H.fits_linear hlin.2.2⟩
  | appendL K a b iha ihb => exact ⟨H.fits_linear hlin.1, iha ε hlin.2.1, ihb ε hlin.2.2⟩
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      dsimp only [aExprE2E]
      rw [aExprE2E_fst]
      exact ⟨H.fits_linear hlin.1, ihl ε hlin.2.1, ihp _ hlin.2.2⟩
  | foldrB _ _ _ _ => exact hlin

theorem PrefixHeadroom.sokPre_e2e {Pt : Type} [BitCodec Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (MP : ModelPrimArgs ℓ Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {U : Shp (liftTy (Pt := Pt) t)}
    (hlin : aExprLin w ℓ H.linCap H.ioLinCap MP ε e)
    (hle : Shp.Le (liftTy (Pt := Pt) t) (aExprShp ℓ MP ε e) U) :
    SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) e)) U :=
  sokPre_e2eExpr_aux MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (H.aExprE2E_of_lin MP ε e hlin)
    (by rw [aExprE2E_fst]; exact hle)

@[simp] theorem smpShpE2E_bool (ℓ : ℕ) (Pt : Type) :
    smpShpE2E ℓ Pt .bool = () := rfl
@[simp] theorem smpShpE2E_index (ℓ N : ℕ) (Pt : Type) :
    smpShpE2E ℓ Pt (.index N) = N - 1 := rfl
@[simp] theorem smpShpE2E_bv256 (ℓ : ℕ) (Pt : Type) :
    smpShpE2E ℓ Pt (.base .bv256) = (1, 256) := rfl
@[simp] theorem smpShpE2E_bv512 (ℓ : ℕ) (Pt : Type) :
    smpShpE2E ℓ Pt (.base .bv512) = (2, 512) := rfl
@[simp] theorem ansShpSessE2E_tr (w ℓ capS : ℕ) (Pt : Type) :
    ansShpSessE2E w ℓ capS Pt .tr = ((capS / 9) / 32 + 1, capS) := rfl
@[simp] theorem ansShpSessE2E_ch (w ℓ capS : ℕ) (Pt : Type) :
    ansShpSessE2E w ℓ capS Pt .ch = ((capS / 9) / 32 + 1, capS) := rfl
@[simp] theorem ansShpSessE2E_dl (w ℓ capS : ℕ) (Pt : Type) :
    ansShpSessE2E w ℓ capS Pt .dl =
      ((), ((2 ^ w - 1 : ℕ), ((2 ^ w - 1 : ℕ), ((ℓ / 32 + 1 : ℕ), 8 * ℓ)))) := rfl
@[simp] theorem ansShpSessE2E_ij (w ℓ capS : ℕ) (Pt : Type) :
    ansShpSessE2E w ℓ capS Pt .ij =
      ((), ((2 ^ w - 1 : ℕ), ((2 ^ w - 1 : ℕ), ((ℓ / 32 + 1 : ℕ), 8 * ℓ)))) := rfl
@[simp] theorem ansShpSessE2E_cr (w ℓ capS : ℕ) (Pt : Type) :
    ansShpSessE2E w ℓ capS Pt .cr = (0, capS) := rfl

@[expose] def smpShpE2ERaw (ℓ : ℕ) (Pt : Type) :
    (s : _root_.ReductionDsl.UniformSamplerTag CryptoVerification.E2E.Costed.E2EUnifBase) →
      Shp (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSamplers ℓ).sTy s))
  | .bool => ()
  | .index N => N - 1
  | .base .bv256 => (1, 256)
  | .base .bv512 => (2, 512)

@[expose] def ansShpSessE2ERaw (w ℓ capS : ℕ) (Pt : Type) :
    (g : CryptoVerification.E2E.Costed.E2ESessionTag) →
      Shp (liftTy (Pt := Pt) ((CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ).cod g))
  | .tr | .ch => ((capS / 9) / 32 + 1, capS)
  | .dl | .ij => ((), ((2 ^ w - 1 : ℕ), ((2 ^ w - 1 : ℕ), ((ℓ / 32 + 1 : ℕ), 8 * ℓ))))
  | .cr => (0, capS)

@[expose] def aCompSessShp (w ℓ capS : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t →
      Shp (liftTy (Pt := Pt) t)
  | _, _, ε, .ret e => aExprShp ℓ MP ε e
  | Γ, _, ε, .bind (t := a) c k =>
      aCompSessShp w ℓ capS MP (Γ := a :: Γ) (.cons (aCompSessShp w ℓ capS MP ε c) ε) k
  | _, t, ε, .ite _ c d =>
      Shp.max (liftTy (Pt := Pt) t) (aCompSessShp w ℓ capS MP ε c) (aCompSessShp w ℓ capS MP ε d)
  | Γ, u, ε, .caseOpt (t := a) e n s =>
      let re := aExprShp ℓ MP ε e
      Shp.max (liftTy (Pt := Pt) u) (aCompSessShp w ℓ capS MP ε n)
        (aCompSessShp w ℓ capS MP (Γ := a :: Γ) (.cons (show Shp (liftTy (Pt := Pt) a) from re) ε) s)
  | Γ, v, ε, .caseSum (t := a) (u := b) e l r =>
      let re := aExprShp ℓ MP ε e
      Shp.max (liftTy (Pt := Pt) v)
        (aCompSessShp w ℓ capS MP (Γ := a :: Γ) (.cons re.1 ε) l)
        (aCompSessShp w ℓ capS MP (Γ := b :: Γ) (.cons re.2 ε) r)
  | _, _, _, .sample s _ => smpShpE2ERaw ℓ Pt s
  | _, _, _, .query g _ => ansShpSessE2ERaw w ℓ capS Pt g
  | Γ, t, ε, .iter n e body =>
      loopShpPure (liftTy (Pt := Pt) t)
        (fun s => aCompSessShp w ℓ capS MP (Γ := t :: Γ) (.cons s ε) body)
        (aExprShp ℓ MP ε e) n
  | _, _, ε, .findM _ l _ => (aExprShp ℓ MP ε l).2
  | _, _, _, .anyM _ _ _ => ()
  | Γ, _, ε, .mapM (t := a) K l f =>
      let rl := aExprShp ℓ MP ε l
      ((min K rl.1 : ℕ), aCompSessShp w ℓ capS MP (Γ := a :: Γ) (.cons rl.2 ε) f)
  | Γ, .prod .bool (.list t), ε, .consumeFirstM _ l _ mk =>
      let rl := aExprShp ℓ MP ε l
      let rmk := aExprShp ℓ MP (Γ := t :: Γ) (.cons rl.2 ε) mk
      ((), (rl.1, Shp.max (liftTy (Pt := Pt) t) rl.2 rmk))
  | Γ, u, ε, .foldM (t := a) K l z f =>
      let rl := aExprShp ℓ MP ε l; let rz := aExprShp ℓ MP ε z
      loopShpPure (liftTy (Pt := Pt) u)
        (fun s => aCompSessShp w ℓ capS MP (Γ := a :: u :: Γ) (.cons rl.2 (.cons s ε)) f)
        rz (min K rl.1)

theorem aCompE2ESess_fst (w ℓ capS : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (ε : AEnv (liftCtx (Pt := Pt) Γ))
      (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t),
      (aCompE2ESess w ℓ capS MP ε c).1 = aCompSessShp w ℓ capS MP ε c := by
  intro Γ t ε c
  induction c with
  | sample s _ => rcases s with _ | _ | (_ | _) <;> rfl
  | query g _ => cases g <;> rfl
  | iter n e body ihb =>
      dsimp only [aCompE2ESess, aCompSessShp]
      rw [aExprE2E_fst]
      exact loopShp_eq_loopShpPure _ _ _ (fun s => ihb (.cons s ε)) _ _
  | foldM K l z f ihf =>
      dsimp only [aCompE2ESess, aCompSessShp]
      rw [aExprE2E_fst, aExprE2E_fst]
      exact loopShp_eq_loopShpPure _ _ _ (fun s => ihf (.cons _ (.cons s ε))) _ _
  | _ => simp only [aCompE2ESess, aCompSessShp, aExprE2E_fst, *]

@[expose] def aCompCoinShp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t →
      Shp (liftTy (Pt := Pt) t)
  | _, _, ε, .ret e => aExprShp ℓ MP ε e
  | Γ, _, ε, .bind (t := a) c k =>
      aCompCoinShp ℓ MP (Γ := a :: Γ) (.cons (aCompCoinShp ℓ MP ε c) ε) k
  | _, t, ε, .ite _ c d =>
      Shp.max (liftTy (Pt := Pt) t) (aCompCoinShp ℓ MP ε c) (aCompCoinShp ℓ MP ε d)
  | Γ, u, ε, .caseOpt (t := a) e n s =>
      let re := aExprShp ℓ MP ε e
      Shp.max (liftTy (Pt := Pt) u) (aCompCoinShp ℓ MP ε n)
        (aCompCoinShp ℓ MP (Γ := a :: Γ) (.cons (show Shp (liftTy (Pt := Pt) a) from re) ε) s)
  | Γ, v, ε, .caseSum (t := a) (u := b) e l r =>
      let re := aExprShp ℓ MP ε e
      Shp.max (liftTy (Pt := Pt) v)
        (aCompCoinShp ℓ MP (Γ := a :: Γ) (.cons re.1 ε) l)
        (aCompCoinShp ℓ MP (Γ := b :: Γ) (.cons re.2 ε) r)
  | _, _, _, .sample s _ => smpShpE2ERaw ℓ Pt s
  | _, _, _, .query q _ => Empty.elim q
  | Γ, t, ε, .iter n e body =>
      loopShpPure (liftTy (Pt := Pt) t)
        (fun s => aCompCoinShp ℓ MP (Γ := t :: Γ) (.cons s ε) body)
        (aExprShp ℓ MP ε e) n
  | _, _, ε, .findM _ l _ => (aExprShp ℓ MP ε l).2
  | _, _, _, .anyM _ _ _ => ()
  | Γ, _, ε, .mapM (t := a) K l f =>
      let rl := aExprShp ℓ MP ε l
      ((min K rl.1 : ℕ), aCompCoinShp ℓ MP (Γ := a :: Γ) (.cons rl.2 ε) f)
  | Γ, .prod .bool (.list t), ε, .consumeFirstM _ l _ mk =>
      let rl := aExprShp ℓ MP ε l
      let rmk := aExprShp ℓ MP (Γ := t :: Γ) (.cons rl.2 ε) mk
      ((), (rl.1, Shp.max (liftTy (Pt := Pt) t) rl.2 rmk))
  | Γ, u, ε, .foldM (t := a) K l z f =>
      let rl := aExprShp ℓ MP ε l; let rz := aExprShp ℓ MP ε z
      loopShpPure (liftTy (Pt := Pt) u)
        (fun s => aCompCoinShp ℓ MP (Γ := a :: u :: Γ) (.cons rl.2 (.cons s ε)) f)
        rz (min K rl.1)

@[expose] def smpLinOk (linCap : ℕ) :
    _root_.ReductionDsl.UniformSamplerTag CryptoVerification.E2E.Costed.E2EUnifBase → Prop
  | .index N => N - 1 ≤ linCap
  | _ => True

@[expose] def aCompSessLin (w ℓ capS linCap ioLinCap : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t → Prop
  | _, _, ε, .ret e => aExprLin w ℓ linCap ioLinCap MP ε e
  | Γ, _, ε, .bind (t := a) c k =>
      let rc := aCompSessShp w ℓ capS MP ε c
      aCompSessLin w ℓ capS linCap ioLinCap MP ε c ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP (Γ := a :: Γ) (.cons rc ε) k
  | _, _, ε, .ite b c d =>
      aExprLin w ℓ linCap ioLinCap MP ε b ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP ε c ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP ε d
  | Γ, _, ε, .caseOpt (t := a) e n s =>
      let re := aExprShp ℓ MP ε e
      aExprLin w ℓ linCap ioLinCap MP ε e ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP ε n ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP (Γ := a :: Γ)
          (.cons (show Shp (liftTy (Pt := Pt) a) from re) ε) s
  | Γ, _, ε, .caseSum (t := a) (u := b) e l r =>
      let re := aExprShp ℓ MP ε e
      aExprLin w ℓ linCap ioLinCap MP ε e ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP (Γ := a :: Γ) (.cons re.1 ε) l ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP (Γ := b :: Γ) (.cons re.2 ε) r
  | _, _, ε, .sample s e =>
      aExprLin w ℓ linCap ioLinCap MP ε e ∧ smpLinOk linCap s
  | _, _, ε, .query _ e =>
      aExprLin w ℓ linCap ioLinCap MP ε e
  | Γ, _, ε, .findM (t := a) K l p | Γ, _, ε, .anyM (t := a) K l p
  | Γ, _, ε, .mapM (t := a) K l p =>
      let rl := aExprShp ℓ MP ε l
      K ≤ linCap ∧ aExprLin w ℓ linCap ioLinCap MP ε l ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP (Γ := a :: Γ) (.cons rl.2 ε) p
  | Γ, .prod .bool (.list t), ε, .consumeFirstM K l p mk =>
      let rl := aExprShp ℓ MP ε l
      (qFreeE2E l && qFreeE2E mk) = true ∧ K ≤ linCap ∧
        aExprLin w ℓ linCap ioLinCap MP ε l ∧
        aCompSessLin w ℓ capS linCap ioLinCap MP (Γ := t :: Γ) (.cons rl.2 ε) p ∧
        aExprLin w ℓ linCap ioLinCap MP (Γ := t :: Γ) (.cons rl.2 ε) mk
  | _, _, ε, .iter n e body => (aCompE2ESess w ℓ capS MP ε (.iter n e body)).2
  | _, _, ε, .foldM K l z f => (aCompE2ESess w ℓ capS MP ε (.foldM K l z f)).2

@[expose] def aCompCoinLin (w ℓ linCap ioLinCap : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      AEnv (liftCtx (Pt := Pt) Γ) →
      Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ)) Γ t → Prop
  | _, _, ε, .ret e => aExprLin w ℓ linCap ioLinCap MP ε e
  | Γ, _, ε, .bind (t := a) c k =>
      let rc := aCompCoinShp ℓ MP ε c
      aCompCoinLin w ℓ linCap ioLinCap MP ε c ∧
        aCompCoinLin w ℓ linCap ioLinCap MP (Γ := a :: Γ) (.cons rc ε) k
  | _, _, ε, .ite b c d =>
      aExprLin w ℓ linCap ioLinCap MP ε b ∧
        aCompCoinLin w ℓ linCap ioLinCap MP ε c ∧
        aCompCoinLin w ℓ linCap ioLinCap MP ε d
  | Γ, _, ε, .caseOpt (t := a) e n s =>
      let re := aExprShp ℓ MP ε e
      aExprLin w ℓ linCap ioLinCap MP ε e ∧
        aCompCoinLin w ℓ linCap ioLinCap MP ε n ∧
        aCompCoinLin w ℓ linCap ioLinCap MP (Γ := a :: Γ)
          (.cons (show Shp (liftTy (Pt := Pt) a) from re) ε) s
  | Γ, _, ε, .caseSum (t := a) (u := b) e l r =>
      let re := aExprShp ℓ MP ε e
      aExprLin w ℓ linCap ioLinCap MP ε e ∧
        aCompCoinLin w ℓ linCap ioLinCap MP (Γ := a :: Γ) (.cons re.1 ε) l ∧
        aCompCoinLin w ℓ linCap ioLinCap MP (Γ := b :: Γ) (.cons re.2 ε) r
  | _, _, ε, .sample s e =>
      aExprLin w ℓ linCap ioLinCap MP ε e ∧ smpLinOk linCap s
  | _, _, _, .query q _ => Empty.elim q
  | Γ, _, ε, .findM (t := a) K l p | Γ, _, ε, .anyM (t := a) K l p
  | Γ, _, ε, .mapM (t := a) K l p =>
      let rl := aExprShp ℓ MP ε l
      K ≤ linCap ∧ aExprLin w ℓ linCap ioLinCap MP ε l ∧
        aCompCoinLin w ℓ linCap ioLinCap MP (Γ := a :: Γ) (.cons rl.2 ε) p
  | Γ, .prod .bool (.list t), ε, .consumeFirstM K l p mk =>
      let rl := aExprShp ℓ MP ε l
      (qFreeE2E l && qFreeE2E mk) = true ∧ K ≤ linCap ∧
        aExprLin w ℓ linCap ioLinCap MP ε l ∧
        aCompCoinLin w ℓ linCap ioLinCap MP (Γ := t :: Γ) (.cons rl.2 ε) p ∧
        aExprLin w ℓ linCap ioLinCap MP (Γ := t :: Γ) (.cons rl.2 ε) mk
  | _, _, ε, .iter n e body => (aCompE2ECoin w ℓ MP ε (.iter n e body)).2
  | _, _, ε, .foldM K l z f => (aCompE2ECoin w ℓ MP ε (.foldM K l z f)).2

theorem PrefixHeadroom.aCompE2ESess_of_lin {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (ε : AEnv (liftCtx (Pt := Pt) Γ))
      (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t),
      aCompSessLin w ℓ capS H.linCap H.ioLinCap MP ε c →
        (aCompE2ESess w ℓ capS MP ε c).2 := by
  intro Γ t ε c hlin
  induction c with
  | ret e => exact H.aExprE2E_of_lin MP ε e hlin
  | bind c k ihc ihk =>
      dsimp only [aCompE2ESess]
      rw [aCompE2ESess_fst]
      exact ⟨ihc ε hlin.1, ihk _ hlin.2⟩
  | ite b c d ihc ihd => exact ⟨H.aExprE2E_of_lin MP ε b hlin.1, ihc ε hlin.2.1, ihd ε hlin.2.2⟩
  | caseOpt e nb sb ihn ihs =>
      dsimp only [aCompE2ESess]
      rw [aExprE2E_fst]
      exact ⟨H.aExprE2E_of_lin MP ε e hlin.1, ihn ε hlin.2.1, ihs _ hlin.2.2⟩
  | caseSum e l r ihl ihr =>
      dsimp only [aCompE2ESess]
      rw [aExprE2E_fst]
      exact ⟨H.aExprE2E_of_lin MP ε e hlin.1, ihl _ hlin.2.1, ihr _ hlin.2.2⟩
  | sample s e =>
      refine ⟨H.aExprE2E_of_lin MP ε e hlin.1, ?_⟩
      rcases s with _ | N | (_ | _)
      · exact trivial
      · exact H.fits_linear hlin.2
      · exact trivial
      · exact trivial
  | query _ e => exact H.aExprE2E_of_lin MP ε e hlin
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      dsimp only [aCompE2ESess]
      rw [aExprE2E_fst]
      exact ⟨H.fits_linear hlin.1, H.aExprE2E_of_lin MP ε l hlin.2.1, ihp _ hlin.2.2⟩
  | consumeFirstM K l p mk ihp =>
      dsimp only [aCompE2ESess]
      rw [aExprE2E_fst]
      exact ⟨hlin.1, H.fits_linear hlin.2.1, H.aExprE2E_of_lin MP ε l hlin.2.2.1,
        ihp _ hlin.2.2.2.1, H.aExprE2E_of_lin MP _ mk hlin.2.2.2.2⟩
  | iter _ _ _ | foldM _ _ _ _ => exact hlin

theorem PrefixHeadroom.sokPre_sess {Pt : Type} [BitCodec Pt] [Zero Pt]
    {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (MP : ModelPrimArgs ℓ Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    {U : Shp (liftTy (Pt := Pt) t)}
    (hlin : aCompSessLin w ℓ capS H.linCap H.ioLinCap MP ε c)
    (hle : Shp.Le (liftTy (Pt := Pt) t) (aCompSessShp w ℓ capS MP ε c) U) :
    SOKPre w ℓ capS MP H.hw0 ε (liftSessionComp (Pt := Pt) c) U :=
  sokPre_of_aCompE2ESess MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit
    (H.aCompE2ESess_of_lin MP ε c hlin) (by rw [aCompE2ESess_fst]; exact hle)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
