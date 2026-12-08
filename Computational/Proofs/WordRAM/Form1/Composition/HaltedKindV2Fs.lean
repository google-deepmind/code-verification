/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`FinishStartCert`, `prepStartSpkClampedE`, `compKindQueryCode17`, `SetupFits32` in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.UnifiedWalker
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2PrepStart
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# V2 Unified `PrepStartSpk` & `FinishStartCert` Engine (`HaltedKindV2Fs`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Replaces both
`AutoCompHaltedKindPrepStart` and `AutoCompHaltedKindFs` by certifying `bhE2EGuardE` ONCE via
`AutoAbsIntV2` (`kindPureCostHooks ℓ 27200 Pt` + `keok_of_costGate`) and deriving both
`prepStartSpk_kindOK` and `finishStartCert_spec17_true` directly from it.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Fs

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp B BV256 Env Expr FinT IdKey Ops PB PK Ty U32 Var
  atomicE2EOps atomicPureOps atomicSig bits drRecvChainT drSenderChainT ghostPartsT keyIndRT sidT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy finishSpkWithPqrClampedBodyE
  finishStartSpkHaltedClampedE initKemFailSessionTrackE2EE initKemTrackE2EE liftE2EExpr
  liftE2EExpr_cost liftE2EExpr_eval liftE2EOp liftPureOp spkBodyArgTy wk1E)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bndIkB bndOpkB bndPqB bndSpkB eAny eCaseOpt
  eCaseSum eFind eLet hdrEkA hdrOpkId hdrPqId hdrSpkId optMapE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin (finishSpkWithPqrClampedBodyE_cost_eq
  finishStartSpkHaltedClampedCostAct)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhBaseOpkOkE bhE2EGuardE drvBase
  drvConsumedOpks drvCorrPrins drvInstMeta drvInsts drvRevSpks drvSetInstsAndMetaE e2eSidEqE
  extractDrKey32E extractSpkSk32E finishStartSlotE finishStartSpkGenE guardCheckPrinOpkE
  guardCorrOkE guardFindBundleE guardOpkAvailableE imOpkId imRespPrin imRespSpkIdx
  initFixedSpkAliceE initFixedSpkBobE initFixedSpkGsE listSnocE mbBundles mbOpks mbPrins mbSends
  miHdr miSid)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp eval_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVal
  liftVar)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (bundleT hdrT)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs NatAbs OptTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue
  RelTrue absEnvOfAEnv absValOfShp autoExprRel_and autoExprRel_eqN autoExprRel_fst
  autoExprRel_ite_simple autoExprRel_nat autoExprRel_none_check autoExprRel_op_hook
  autoExprRel_pair autoExprRel_snd autoExprRel_some_check autoExprRel_var
  sat_absEnvOfAEnv_of_envSat shpBaseAbs)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_publicKey_length)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (EnvSat Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (encode_idKey_len)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS e2eOpGuardCap e2eOpRawExt
  e2eOpSer e2eOpSer_bits layKB layK_sLay_le sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.caseSum KEOK.conseq
  KEOK.ghostStateJoin KEOK.renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert (e_fs ε_fs
  finishStart_keok_of_hwalk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (braid_keok trkArgC
  trkLitC u64_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (FinishStartCert)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj (KEOK.fst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (baseCap codecShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindDrvShpK
  kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.caseOpt
  KEOK.letE KEOK.pair compKindQueryCode17 kindDrvShp kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness (spqrQryOK_negInit_xq17_sharp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2PrepStart (anyB_cost0 findB_cost0
  fits_opFitsK_of_hFio fsGuardRen guardBodyRaw guardBody_keok guardOpCond guardOpHooks
  guardOpHooks_sound guardOpIo guardOpVal keok_mono keok_renameM keok_triv letE_cost0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (KEOK.liftLet1
  KEOK.snocAtomic KEOK.some KEOK.tabledSimple KEOK.zeroWork KEOK.zeroWork_eq costGateOpW
  exists_liftEnv exprOps_liftE2EExpr_pure exprOps_mono fits_of_lt64 fits_opFitsK_of_le40
  isZeroWork keok_of_autoExprOKRel kindBaseAbs kindPureOpIo kindPureOpWork
  sessDomSer_noNat_time_le tightB tightShp xq17_static_t24_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (ghostJoinPartsShpW)

/-! ## §1. Unified Static `XQ17` Witnesses -/

section InlineQryWitnesses

open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)

private theorem xq17_sessionKeyPairGen_le (S : Setup) (ℓ w : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨liftE2EOp (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr .sessionKeyPairGen)), rfl⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨liftE2EOp (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr .sessionKeyPairGen)), rfl⟩)) x + 6 ≤
      600000 := by
  have hw192 : w ≤ 192 := hWin.2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin (.inr (.inr (.inl .sessionKeyPairGen))) rfl rfl rfl
    (fun _ => rfl) x
    (by
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.sym .sessionKeyPairGen) rfl rfl rfl x)
    306
    (le_trans (layK_sLay_le ℓ Pt _ _) (by
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, _root_.ReductionDsl.AtomicSymOp.cod, PK, BV256, layKB]; omega))
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w (.inr (.inr (.inl .sessionKeyPairGen))) rfl rfl x)
  have hpf := congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.sym .sessionKeyPairGen))
    (sessDomTy ℓ Pt (.sym .sessionKeyPairGen)) rfl x)
  have htag := sessOpTagBits_len_le (.sym .sessionKeyPairGen) rfl
  let x0 : BitVec 256 := x
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨.inr (.inr (.inl .sessionKeyPairGen)), rfl⟩)) x)).length ≤ 278 := by
    refine (le_of_eq hb.symm).trans ((le_of_eq hpf).trans ?_)
    clear hb hpf h
    rw [List.length_append, List.length_append]
    change 2 + (sessOpTagBits (.sym .sessionKeyPairGen)).length + (BitCodec.encode x0).length ≤ 278
    rw [encode_bv_length x0]
    generalize (sessOpTagBits (.sym .sessionKeyPairGen)).length = tlen at htag ⊢
    omega
  have hcap : e2eOpGuardCap ℓ (.inr (.inr (.inl .sessionKeyPairGen)) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) = 1024 := rfl
  have hraw : e2eOpRawExt ℓ (.inr (.inr (.inl .sessionKeyPairGen)) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) 0 = 131072 := by
    change 2 ^ 17 = 131072; norm_num
  clear hb hpf htag
  rw [hcap, hraw] at h; dsimp only [liftE2EOp]; omega

private theorem xq17_spqrV1InitOp_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) x + 6 ≤ 20027648 := by
  have hw192 : w ≤ 192 := hWin.2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl rfl rfl
    (fun _ => rfl) x
    (by
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.spqr .spqrV1InitOp) rfl rfl rfl x)
    300
    (le_trans (layK_sLay_le ℓ Pt _ _) (by
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, _root_.ReductionDsl.AtomicSpqrKemOp.cod, B, BV256, layKB]; omega))
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl rfl x)
  have hpf := congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.spqr .spqrV1InitOp))
    (sessDomTy ℓ Pt (.spqr .spqrV1InitOp)) rfl x)
  have htag := sessOpTagBits_len_le (.spqr .spqrV1InitOp) rfl
  let x0 : Bool × BitVec 256 := x
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) x)).length ≤ 512 := by
    refine (le_of_eq hb.symm).trans ((le_of_eq hpf).trans ?_)
    clear hb hpf h
    rw [List.length_append, List.length_append]
    change 2 + (sessOpTagBits (.spqr .spqrV1InitOp)).length +
      (BitCodec.encode x0.1 ++ BitCodec.encode x0.2).length ≤ 512
    rw [List.length_append, encode_bv_length x0.2]
    have hb1 : (BitCodec.encode x0.1).length = 1 := rfl
    rw [hb1]
    generalize (sessOpTagBits (.spqr .spqrV1InitOp)).length = tlen at htag ⊢
    omega
  have hcap : e2eOpGuardCap ℓ (.inr (.inr (.inr (.inl .spqrV1InitOp))) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) = 65536 := by
    change 2 ^ 16 = 65536; norm_num
  have hraw : e2eOpRawExt ℓ (.inr (.inr (.inr (.inl .spqrV1InitOp))) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) 0 = 131072 := by
    change 2 ^ 17 = 131072; norm_num
  clear hb hpf htag
  rw [hcap, hraw] at h; omega

private theorem xq17_sessRcc_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨.inr (.inr (.inl .sessionRootCreateChain)), rfl⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨.inr (.inr (.inl .sessionRootCreateChain)), rfl⟩)) x + 6 ≤ 839296 := by
  have hw192 : w ≤ 192 := hWin.2
  have h := xq17_static_t24_le S ℓ w Pt MP hWin (.inr (.inr (.inl .sessionRootCreateChain))) rfl rfl
    rfl (fun _ => rfl) x
    (by
      dsimp only [e2eOpSer, NSerS.ofNSerI]
      exact sessDomSer_noNat_time_le (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false, true]
        (.sym .sessionRootCreateChain) rfl rfl rfl x)
    500
    (le_trans (layK_sLay_le ℓ Pt _ _) (by
      dsimp only [e2eIface, liftIface, addRest, withOpQ, Sum.elim, Option.get, modelRawTbl,
        e2eRawTbl, _root_.ReductionDsl.AtomicSymOp.cod, B, PK, BV256, layKB]; omega))
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w (.inr (.inr (.inl .sessionRootCreateChain))) rfl rfl x)
  have hpf := congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.sym .sessionRootCreateChain))
    (sessDomTy ℓ Pt (.sym .sessionRootCreateChain)) rfl x)
  have htag := sessOpTagBits_len_le (.sym .sessionRootCreateChain) rfl
  let x0 : BitVec 256 × PublicKey × BitVec 256 := x
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨.inr (.inr (.inl .sessionRootCreateChain)), rfl⟩)) x)).length ≤ 1024 := by
    refine (le_of_eq hb.symm).trans ((le_of_eq hpf).trans ?_)
    clear hb hpf h
    rw [List.length_append, List.length_append]
    change 2 + (sessOpTagBits (.sym .sessionRootCreateChain)).length +
      (BitCodec.encode x0.1 ++ (BitCodec.encode x0.2.1 ++ BitCodec.encode x0.2.2)).length ≤ 1024
    rw [List.length_append, List.length_append, encode_bv_length x0.1, encode_publicKey_length x0.2.1,
      encode_bv_length x0.2.2]
    generalize (sessOpTagBits (.sym .sessionRootCreateChain)).length = tlen at htag ⊢
    omega
  have hcap : e2eOpGuardCap ℓ (.inr (.inr (.inl .sessionRootCreateChain)) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) = 1024 := rfl
  have hraw : e2eOpRawExt ℓ (.inr (.inr (.inl .sessionRootCreateChain)) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) 0 = 131072 := by
    change 2 ^ 17 = 131072; norm_num
  clear hb hpf htag
  rw [hcap, hraw] at h; omega

end InlineQryWitnesses

/-! ## §2. Shared Helpers & `extractDrKey32E` / `extractSpkSk32E` (`AutoAbsIntV2`) -/

section Helpers

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

omit [BitCodec Pt] in
private theorem lift_pbytesLen32 {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((CryptoVerification.E2E.Costed.E2EPureOp.pbytesLen 32).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.pbytesLen 32) a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.pbytesLen 32))) (liftE2EExpr (Pt := Pt) a) := rfl

omit [BitCodec Pt] in
private theorem lift_pbytesToBv256 {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.E2EPureOp.pbytesToBv256.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .pbytesToBv256 a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .pbytesToBv256)) (liftE2EExpr (Pt := Pt) a) := rfl

omit [BitCodec Pt] in
private theorem lift_idKeyOfPbytes {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.E2EPureOp.idKeyOfPbytes.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .idKeyOfPbytes a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .idKeyOfPbytes)) (liftE2EExpr (Pt := Pt) a) := rfl

omit [BitCodec Pt] in
private theorem lift_u32Lit (val : BitVec 32) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((CryptoVerification.E2E.Costed.E2EPureOp.u32Lit val).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.u32Lit val) a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.u32Lit val))) (liftE2EExpr (Pt := Pt) a) := rfl

omit [BitCodec Pt] in
private theorem lift_ghostStateJoin {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.E2EPureOp.ghostStateJoin.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .ghostStateJoin a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .ghostStateJoin)) (liftE2EExpr (Pt := Pt) a) := rfl

omit [BitCodec Pt] in
private theorem lift_sessionKeyPairGen {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.E2ECryptoOp.sessionKeyPairGen.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2eCryptoOp .sessionKeyPairGen a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inr (.inr (.inl .sessionKeyPairGen))) (liftE2EExpr (Pt := Pt) a) := rfl

omit [BitCodec Pt] in
private theorem lift_spqrV1InitOp {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.E2ECryptoOp.spqrV1InitOp.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2eCryptoOp .spqrV1InitOp a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inr (.inr (.inr (.inl .spqrV1InitOp)))) (liftE2EExpr (Pt := Pt) a) := rfl

omit [BitCodec Pt] in
private theorem lift_sessionRootCreateChain {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.E2ECryptoOp.sessionRootCreateChain.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2eCryptoOp .sessionRootCreateChain a) =
      Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inr (.inr (.inl .sessionRootCreateChain))) (liftE2EExpr (Pt := Pt) a) := rfl

private theorem pbLen_le_of_sat_2p17 {s₁ : ℕ} {x : (PB (ℓ := ℓ) (Pt := Pt) 32).denote}
    (h : Sat (aEnc ℓ Pt) (PB 32) (s₁, 2 ^ 17) x) : x.length ≤ 2 ^ 17 := by
  have h2 : (aEnc ℓ Pt (.pbytes 32) x).length ≤ 2 ^ 17 := h.2
  rw [aEnc_pbytes_length] at h2; omega

private theorem sat_sum_inr_val {a b : Ty (atomicSig ℓ Pt)} {sa : Shp a} {sb : Shp b}
    {v : (Ty.sum a b).denote} {y : b.denote}
    (h : Sat (aEnc ℓ Pt) (.sum a b) (sa, sb) v) (heq : v = Sum.inr y) : Sat (aEnc ℓ Pt) b sb y := by
  rw [heq] at h; exact h

private theorem sat_sum_inr {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {sa : Shp a} {sb : Shp b}
    {ρ : Env (b :: .sum a b :: Γ)}
    (h : Sat (aEnc ℓ Pt) (.sum a b) (sa, sb) (envHd (envTl ρ)))
    (heq : Sum.inr (envHd ρ) = (Expr.var (O := O) .zero).eval (envTl ρ)) :
    Sat (aEnc ℓ Pt) b sb (envHd ρ) := by
  rcases ρ with _ | ⟨y, _ | ⟨x, _⟩⟩; exact sat_sum_inr_val h heq.symm

private theorem sat_sum_inl {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {sa : Shp a} {sb : Shp b}
    {ρ : Env (a :: .sum a b :: Γ)}
    (h : Sat (aEnc ℓ Pt) (.sum a b) (sa, sb) (envHd (envTl ρ)))
    (heq : Sum.inl (envHd ρ) = (Expr.var (O := O) .zero).eval (envTl ρ)) :
    Sat (aEnc ℓ Pt) a sa (envHd ρ) := by
  rcases ρ with _ | ⟨y, _ | ⟨x, _⟩⟩
  simp only [Expr.eval, Env.get, envHd, envTl] at heq h ⊢
  rw [← heq] at h; exact h

private theorem keok_caseSum_none_left {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {ee : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.sum a b)}
    {er : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (b :: Γ) (.opt t)}
    {P : Env Γ → Prop} {Br : ℕ} (he : isZeroWork ee = true)
    (hr : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Sum.inr (envHd ρ') = ee.eval (envTl ρ')) er (fun _ _ => True) Br) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseSum ee .none er) (fun _ _ => True) Br :=
  keok_triv (KEOK.caseSum (Be := 0) (Bbody := Br) (Qe := fun ρ v => v = ee.eval ρ)
    (Q := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) ee he)
    (KEOK.zeroWork (B := Br) .none rfl (fun _ _ => trivial)) hr) (by omega)

private theorem pq_len_le_352000_of_sat_cap {s₁ : ℕ} (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) 32) (s₁, 2 ^ 16) bs) : bs.length ≤ 352000 := by
  have h2 : (aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 16 := h.2
  rw [aEnc_bytes_length] at h2; omega

private theorem sat_ghostJoinPartsShpW_zero_of_proj
    (x : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hx7 : x.2.2.2.2.2.2.2.1 = 0)
    (hcl : x.2.2.2.2.2.2.2.2.1.length ≤ 5) (hce : ∀ e ∈ x.2.2.2.2.2.2.2.2.1, e ≤ 0)
    (hrl : x.2.2.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hrc : ∀ rc ∈ x.2.2.2.2.2.2.2.2.2.2.1, rc.2.2.length ≤ 2000)
    (hpq : x.2.2.2.2.2.2.2.2.2.2.2.length ≤ 352000) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW 0) x := by
  rcases x with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pq⟩
  dsimp only at hx7 hcl hce hrl hrc hpq; subst hx7
  dsimp only [ghostPartsT, drRecvChainT, drSenderChainT, PK, IdKey, BV256, U32, B,
    ghostJoinPartsShpW, Sat, atomicSig]
  refine ⟨trivial,
    ⟨le_rfl, by change (BitCodec.encode ver).length ≤ 32; rw [encode_bv_length]⟩,
    ⟨le_rfl, by change (BitCodec.encode locId).length ≤ 256; rw [encode_idKey_len]⟩,
    ?_, ⟨le_rfl, by change (BitCodec.encode rk).length ≤ 256; rw [encode_bv_length]⟩,
    ⟨le_rfl, by change (BitCodec.encode prevCtr).length ≤ 32; rw [encode_bv_length]⟩,
    trivial, le_rfl, ⟨hcl, hce⟩, ?_, ⟨hrl, ?_⟩, ?_⟩
  · cases remId? with
    | none => exact trivial
    | some r => exact ⟨le_rfl, by change (BitCodec.encode r).length ≤ 256; rw [encode_idKey_len]⟩
  · cases sc? with
    | none => exact trivial
    | some sc =>
        rcases sc with ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
        exact ⟨⟨⟨le_rfl, by change (BitCodec.encode pub).length ≤ 256; rw [pk_len]⟩,
            ⟨le_rfl, by change (BitCodec.encode priv).length ≤ 256; rw [encode_bv_length]⟩⟩,
          ⟨⟨le_rfl, by change (BitCodec.encode ck).length ≤ 256; rw [encode_bv_length]⟩,
            ⟨le_rfl, by change (BitCodec.encode idx).length ≤ 32; rw [encode_bv_length]⟩⟩⟩
  · intro rc hmem
    rcases rc with ⟨pub, ⟨ck?, mks⟩⟩
    have hmk := hrc _ hmem
    refine ⟨⟨le_rfl, by change (BitCodec.encode pub).length ≤ 256; rw [pk_len]⟩, ?_,
      ⟨hmk, fun m _ => ⟨⟨le_rfl, by change (BitCodec.encode m.1).length ≤ 256; rw [encode_bv_length]⟩,
        ⟨le_rfl, by change (BitCodec.encode m.2).length ≤ 32; rw [encode_bv_length]⟩⟩⟩⟩
    cases ck? with
    | none => exact trivial
    | some ck =>
        exact ⟨⟨le_rfl, by change (BitCodec.encode ck.1).length ≤ 256; rw [encode_bv_length]⟩,
          ⟨le_rfl, by change (BitCodec.encode ck.2).length ≤ 32; rw [encode_bv_length]⟩⟩
  · refine ⟨by change (pq.length + 31) / 32 ≤ 11000; omega, ?_⟩
    change (aEnc ℓ Pt (.bytes 32) pq).length ≤ 9 * 352000 + 1
    rw [aEnc_bytes_length]; omega

private theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits
  have h : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

private theorem fits_opFitsK_of_le24 {w X : ℕ} (hWin : RAMWordWindow w) (hX : X ≤ 2 ^ 24) :
    Fits w (opFitsK * w * (X + 1)) :=
  fits_opFitsK_of_le40 hWin (hX.trans (by norm_num))

private theorem fits_of_lt28 {w n : ℕ} (hWin : RAMWordWindow w) (hn : n < 2 ^ 28) :
    Fits w n :=
  fits_of_lt64 hWin (hn.trans (by norm_num))

private def pbytesExtractHooks (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    OpAbsHooks (atomicPureOps ℓ Pt) (kindBaseAbs ℓ Pt) where
  opVal
    | .pbytesLen _, a => ⟨a.2 / 9, false⟩
    | .pbytesToBv256, _ => (1, 256)
    | o, _ => AbsVal.bot (kindBaseAbs ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
  opIo
    | .pbytesLen _, a => a.2 / 288 + (a.2 / 9 + 1) / 256 + 3
    | .pbytesToBv256, a => a.2 / 288 + 3
    | _, _ => 0
  opWork
    | .pbytesLen m, a =>
        0 * ℓ + (1600 * ((m.val + 31) / 32 + m.val + 2) +
          1600 * (a.2 / 288 + (a.2 / 9 + 1) / 256 + 3))
    | .pbytesToBv256, a => 0 * ℓ + (1600 * 32 + 1600 * (a.2 / 288 + 3))
    | _, _ => 0
  opCond
    | .pbytesLen _, _ | .pbytesToBv256, _ => True
    | _, _ => False

private theorem pbytesExtractHooks_sound (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (pbytesExtractHooks ℓ Pt).Sound w (rkPureOpW ℓ Pt w) := by
  intro o a x _ hsat hc
  cases o with
  | pbytesLen m =>
    have hm : (aEnc ℓ Pt (.pbytes m) x).length ≤ a.2 := hsat.2
    rw [aEnc_pbytes_length] at hm
    have hlen : x.length ≤ a.2 / 9 := by omega
    have hb : bits x.length ≤ a.2 / 9 + 1 :=
      (_root_.ReductionDsl.bits_mono hlen).trans (bits_le_succ _)
    clear hsat
    have hio : (atomicPureOps ℓ Pt).ioW (.pbytesLen m) x ≤
        a.2 / 288 + (a.2 / 9 + 1) / 256 + 3 := by
      change (x.length + 31) / 32 + 1 + (bits x.length / 256 + 1) ≤ _
      omega
    have hcost : (atomicPureOps ℓ Pt).cost (.pbytesLen m) ≤ (m.val + 31) / 32 + m.val + 2 := by
      have hbm := bits_le_succ m.val
      change (m.val + 31) / 32 + bits m.val + 1 ≤ _; omega
    refine ⟨hlen, hio, ?_⟩
    dsimp only [rkPureOpW, compSz, pbytesExtractHooks]
    rw [Nat.zero_mul, Nat.zero_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left 1600 hcost) (Nat.mul_le_mul_left 1600 hio)
  | pbytesToBv256 =>
    have hm : (aEnc ℓ Pt (.pbytes 32) x).length ≤ a.2 := hsat.2
    rw [aEnc_pbytes_length] at hm
    have hio : (atomicPureOps ℓ Pt).ioW .pbytesToBv256 x ≤ a.2 / 288 + 3 := by
      change ((x.length + 31) / 32 + 1) + 1 ≤ _; omega
    refine ⟨⟨le_rfl, ?_⟩, hio, ?_⟩
    · change (BitCodec.encode _).length ≤ 256; rw [encode_bv_length]
    · dsimp only [rkPureOpW, compSz, pbytesExtractHooks]
      rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _
  | _ => exact hc.elim

private theorem pbLen32_auto {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AbsEnv (kindBaseAbs ℓ Pt) Γ}
    {e : Expr (atomicPureOps ℓ Pt) Γ (PB (ℓ := ℓ) (Pt := Pt) 32)}
    {Pe : Env Γ → (PB (ℓ := ℓ) (Pt := Pt) 32).denote → Prop}
    (he : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε RelTrue
      e (456, 2 ^ 17) Pe 0) :
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε RelTrue
      (.eqN (.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.pbytesLen 32) e) (.nat 32))
      BoolAbs.top PostTrue 2000000 :=
  autoExprRel_eqN
    (autoExprRel_op_hook (pbytesExtractHooks ℓ Pt) (pbytesExtractHooks_sound ℓ w Pt)
      (.pbytesLen 32) he _ _ _ trivial rfl rfl rfl
      (fits_of_lt28 hWin (by dsimp only [pbytesExtractHooks, kindBaseAbs, shpBaseAbs]; omega))
      (fits_opFitsK_of_le24 hWin (by dsimp only [pbytesExtractHooks]; omega))
      (wOut := 2000000) (by dsimp only [pbytesExtractHooks, PNat.val_ofNat]; omega))
    (autoExprRel_nat (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt) (B := kindBaseAbs ℓ Pt)
      (opW := rkPureOpW ℓ Pt w) (ε := ε) (R := RelTrue) 32 (fits_of_lt28 hWin (by norm_num)))
    (by omega)

private theorem pbToBv_auto {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AbsEnv (kindBaseAbs ℓ Pt) Γ}
    {e : Expr (atomicPureOps ℓ Pt) Γ (PB (ℓ := ℓ) (Pt := Pt) 32)}
    {Pe : Env Γ → (PB (ℓ := ℓ) (Pt := Pt) 32).denote → Prop}
    (he : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε RelTrue
      e (456, 2 ^ 17) Pe 0) :
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε RelTrue
      (.op (O := atomicPureOps ℓ Pt) AtomicPureOp.pbytesToBv256 e) (1, 256) PostTrue 2000000 :=
  autoExprRel_op_hook (pbytesExtractHooks ℓ Pt) (pbytesExtractHooks_sound ℓ w Pt)
    .pbytesToBv256 he _ _ _ trivial rfl rfl rfl
    (fits_of_lt28 hWin (by dsimp only [pbytesExtractHooks, kindBaseAbs, shpBaseAbs]; omega))
    (fits_opFitsK_of_le24 hWin (by dsimp only [pbytesExtractHooks]; omega))
    (wOut := 2000000) (by dsimp only [pbytesExtractHooks]; omega)

private theorem extractDrKey32E_keok {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (e2eSig ℓ))}
    (argE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (harg : isZeroWork (liftE2EExpr (Pt := Pt) argE) = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ => Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt))
        (tightShp _ (codecShp (2 ^ 17) _)) ((liftE2EExpr (Pt := Pt) argE).eval ρ))
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (extractDrKey32E argE))
      (fun _ _ => True) (2 ^ 27) := by
  dsimp only [extractDrKey32E, eCaseSum, v, Ext.wk, liftE2EExpr, lift_pbytesLen32, lift_pbytesToBv256,
    liftVar]
  refine keok_caseSum_none_left harg <| keok_caseSum_none_left rfl <|
    keok_caseSum_none_left rfl <| keok_caseSum_none_left rfl <|
    keok_caseSum_none_left rfl <| keok_caseSum_none_left rfl <|
    keok_caseSum_none_left rfl <| keok_caseSum_none_left rfl ?_
  refine keok_triv (KEOK.caseSum (Be := 0) (Bbody := 2 ^ 27)
    (ee := .var .zero) (Qe := fun ρ v => v = (Expr.var .zero).eval ρ)
    (Q := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) (.var .zero) rfl)
    ?_ (KEOK.zeroWork (B := 2 ^ 27) .none rfl (fun _ _ => trivial))) (by omega)
  have hleaf : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (absEnvOfAEnv (enc := aEnc ℓ Pt)
        (.cons (tightShp (.prod (PB (ℓ := ℓ) (Pt := Pt) 32)
          (.prod (PB (ℓ := ℓ) (Pt := Pt) 32) (PB (ℓ := ℓ) (Pt := Pt) 32))) (codecShp (2 ^ 17) _)) .nil))
      RelTrue
      (pureifyExpr (.ite (.and (.and
        (.eqN (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Sum.inl (Sum.inl (.pbytesLen 32))) (.fst (.var .zero))) (.nat 32))
        (.eqN (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Sum.inl (Sum.inl (.pbytesLen 32))) (.fst (.snd (.var .zero)))) (.nat 32)))
        (.eqN (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Sum.inl (Sum.inl (.pbytesLen 32))) (.snd (.snd (.var .zero)))) (.nat 32)))
        (.some (.pair (.pair
          (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (Sum.inl (Sum.inl .pbytesToBv256)) (.fst (.var .zero)))
          (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (Sum.inl (Sum.inl .pbytesToBv256)) (.fst (.snd (.var .zero)))))
          (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (Sum.inl (Sum.inl .pbytesToBv256)) (.snd (.snd (.var .zero)))))) .none)
        (by simp [ExprOps, IsPureE2EOp]))
      (.any, (((1, 256), (1, 256)), (1, 256))) PostTrue (2 ^ 27) := by
    dsimp only [pureifyExpr, exprUnInl, absEnvOfAEnv, absValOfShp,
      tightShp, tightB, codecShp, baseCap, _root_.ReductionDsl.drKeyT, PB]
    let ε3 : AbsEnv (kindBaseAbs ℓ Pt)
        [.prod (PB (ℓ := ℓ) (Pt := Pt) 32)
          (.prod (PB (ℓ := ℓ) (Pt := Pt) 32) (PB (ℓ := ℓ) (Pt := Pt) 32))] :=
      .cons ((456, 2 ^ 17), (456, 2 ^ 17), (456, 2 ^ 17)) .nil
    change AutoExprOKRel _ _ _ _ ε3 _ _ _ _ _
    have hV0 : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε3 RelTrue
        (.var Var.zero) ((456, 2 ^ 17), (456, 2 ^ 17), (456, 2 ^ 17)) PostTrue 0 :=
      autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := ε3) (R := RelTrue) Var.zero
    have h1 := autoExprRel_fst hV0
    have h2 := autoExprRel_fst (autoExprRel_snd hV0)
    have h3 := autoExprRel_snd (autoExprRel_snd hV0)
    exact autoExprRel_ite_simple (bc := BoolAbs.top)
      (autoExprRel_and (autoExprRel_and (pbLen32_auto hWin h1) (pbLen32_auto hWin h2)
        (wOut := 4000000) (by omega)) (pbLen32_auto hWin h3) (wOut := 6000000) (by omega))
      (autoExprRel_some_check
        (autoExprRel_pair (autoExprRel_pair (pbToBv_auto hWin h1) (pbToBv_auto hWin h2)
          (wOut := 4000000) (by omega)) (pbToBv_auto hWin h3) (wOut := 6000000) (by omega))
        trivial)
      (autoExprRel_none_check (wOut := 0) trivial) (by omega) (by omega)
  refine KEOK.renExpr (Q := fun _ _ => True) (Q' := fun _ _ => True)
    (fun {_} v => match v with | .zero => .zero | .succ v => nomatch v)
    (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
      (Q := fun _ _ => True)
      (P := fun (ρ : Env [.prod (PB (ℓ := ℓ) (Pt := Pt) 32)
          (.prod (PB (ℓ := ℓ) (Pt := Pt) 32) (PB (ℓ := ℓ) (Pt := Pt) 32))]) =>
        Sat (aEnc ℓ Pt) (.prod (PB 32) (.prod (PB 32) (PB 32)))
          (tightShp (.prod (PB 32) (.prod (PB 32) (PB 32))) (codecShp (2 ^ 17) _)) (envHd ρ))
      _ _ hleaf
      (fun ρ hρ => by
        rcases ρ with _ | ⟨x, ρ0⟩; cases ρ0
        exact ⟨sat_absEnvOfAEnv_of_envSat w _ _ ⟨hρ, trivial⟩, trivial⟩)
      (fun _ _ _ _ _ => trivial)) ?_
  intro ρ hP hF
  rcases ρ with _ | ⟨dk, ρ'⟩
  have h1 := sat_sum_inr_val hP.1.1.1.1.1.1.1.1.1 hP.1.1.1.1.1.1.1.1.2.symm
  have h2 := sat_sum_inr h1 hP.1.1.1.1.1.1.1.2
  have h3 := sat_sum_inr h2 hP.1.1.1.1.1.1.2
  have h4 := sat_sum_inr h3 hP.1.1.1.1.1.2
  have h5 := sat_sum_inr h4 hP.1.1.1.1.2
  have h6 := sat_sum_inr h5 hP.1.1.1.2
  have h7 := sat_sum_inr h6 hP.1.1.2
  have h8 := sat_sum_inr h7 hP.1.2
  have h9 := sat_sum_inl h8 hP.2
  exact ⟨.cons dk .nil, h9, ⟨hF.1, trivial⟩,
    (fun _ v => by cases v with | zero => rfl | succ v => nomatch v), fun _ _ => trivial⟩

private theorem extractSpkSk32E_keok {cap : ℕ} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (e2eSig ℓ))}
    (argE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (harg : isZeroWork (liftE2EExpr (Pt := Pt) argE) = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ => Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt))
        (tightShp _ (codecShp (2 ^ 17) _)) ((liftE2EExpr (Pt := Pt) argE).eval ρ))
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (extractSpkSk32E argE))
      (fun _ _ => True) (2 ^ 26) := by
  dsimp only [extractSpkSk32E, eCaseSum, v, Ext.wk, liftE2EExpr, lift_pbytesLen32, lift_pbytesToBv256,
    liftVar]
  refine keok_caseSum_none_left harg <| keok_caseSum_none_left rfl <|
    keok_caseSum_none_left rfl <| keok_caseSum_none_left rfl <|
    keok_caseSum_none_left rfl <| keok_caseSum_none_left rfl <|
    keok_caseSum_none_left rfl <| keok_caseSum_none_left rfl <|
    keok_caseSum_none_left rfl <| keok_caseSum_none_left rfl ?_
  have hleaf : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w)
      (absEnvOfAEnv (enc := aEnc ℓ Pt)
        (.cons (tightShp (PB (ℓ := ℓ) (Pt := Pt) 32) (codecShp (2 ^ 17) _)) .nil))
      RelTrue
      (pureifyExpr (.ite (.eqN (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Sum.inl (Sum.inl (.pbytesLen 32))) (.var .zero)) (.nat 32))
        (.some (.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Sum.inl (Sum.inl .pbytesToBv256)) (.var .zero))) .none)
        (by simp [ExprOps, IsPureE2EOp]))
      (.any, (1, 256)) PostTrue (2 ^ 26) := by
    dsimp only [pureifyExpr, exprUnInl, absEnvOfAEnv, absValOfShp,
      tightShp, tightB, codecShp, baseCap, PB]
    let ε1 : AbsEnv (kindBaseAbs ℓ Pt) [PB (ℓ := ℓ) (Pt := Pt) 32] := .cons (456, 2 ^ 17) .nil
    change AutoExprOKRel _ _ _ _ ε1 _ _ _ _ _
    have hV0 : AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (rkPureOpW ℓ Pt w) ε1 RelTrue
        (.var Var.zero) (456, 2 ^ 17) PostTrue 0 :=
      autoExprRel_var (O := atomicPureOps ℓ Pt) (w := w) (enc := aEnc ℓ Pt)
        (B := kindBaseAbs ℓ Pt) (opW := rkPureOpW ℓ Pt w) (ε := ε1) (R := RelTrue) Var.zero
    exact autoExprRel_ite_simple (bc := BoolAbs.top) (pbLen32_auto hWin hV0)
      (autoExprRel_some_check (pbToBv_auto hWin hV0) trivial)
      (autoExprRel_none_check (wOut := 0) trivial) (by omega) (by omega)
  refine KEOK.renExpr (Q := fun _ _ => True) (Q' := fun _ _ => True)
    (fun {_} v => match v with | .zero => .zero | .succ v => nomatch v)
    (keok_of_autoExprOKRel (cap := cap) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
      (Q := fun _ _ => True)
      (P := fun (ρ : Env [PB (ℓ := ℓ) (Pt := Pt) 32]) =>
        Sat (aEnc ℓ Pt) (PB 32) (tightShp (PB 32) (codecShp (2 ^ 17) _)) (envHd ρ))
      _ _ hleaf
      (fun ρ hρ => by
        rcases ρ with _ | ⟨x, ρ0⟩; cases ρ0
        exact ⟨sat_absEnvOfAEnv_of_envSat w _ _ ⟨hρ, trivial⟩, trivial⟩)
      (fun _ _ _ _ _ => trivial)) ?_
  intro ρ hP hF
  rcases ρ with _ | ⟨sk, ρ'⟩
  have h1 := sat_sum_inr_val hP.1.1.1.1.1.1.1.1.1.1 hP.1.1.1.1.1.1.1.1.1.2.symm
  have h2 := sat_sum_inr h1 hP.1.1.1.1.1.1.1.1.2
  have h3 := sat_sum_inr h2 hP.1.1.1.1.1.1.1.2
  have h4 := sat_sum_inr h3 hP.1.1.1.1.1.1.2
  have h5 := sat_sum_inr h4 hP.1.1.1.1.1.2
  have h6 := sat_sum_inr h5 hP.1.1.1.1.2
  have h7 := sat_sum_inr h6 hP.1.1.1.2
  have h8 := sat_sum_inr h7 hP.1.1.2
  have h9 := sat_sum_inr h8 hP.1.2
  have h10 := sat_sum_inr h9 hP.2
  exact ⟨.cons sk .nil, h10, ⟨hF.1, trivial⟩,
    (fun _ v => by cases v with | zero => rfl | succ v => nomatch v), fun _ _ => trivial⟩

end Helpers

/-! ## §3. `initFixedSpkBobE`, `initFixedSpkAliceE`, & `initFixedSpkGsE` -/

section InitFixedSpk

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)

local notation "QC" => compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
local notation "QDOM" => (fun _ _ => True)

omit [Inhabited Pt] [Zero Pt] in
private theorem u32Lit_fits (hWin : RAMWordWindow w) (v : BitVec 32) :
    True ∧ ValFitsW w (aEnc ℓ Pt) (U32 (ℓ := ℓ) (Pt := Pt)) v ∧ Fits w (opFitsK * w * (1 + 1 + 1)) := by
  have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
  exact ⟨trivial,
    fits_of_lt64 hWin (by change (BitCodec.encode v).length < 2 ^ 64; rw [encode_bv_length]; omega),
    fits_of_lt64 hWin (by dsimp only [opFitsK]; omega)⟩

private theorem initFixedSpkBobE_keok (hℓ : ℓ < 10 ^ 6)
    (_hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Γ : List (Ty (e2eSig ℓ))}
    {idsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)}
    {keysE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          CryptoVerification.E2E.Costed.BV256))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hids : isZeroWork (liftE2EExpr (Pt := Pt) idsE) = true)
    (hkeys : isZeroWork (liftE2EExpr (Pt := Pt) keysE) = true) :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM P
      (liftE2EExpr (Pt := Pt) (initFixedSpkBobE idsE keysE)) (fun _ _ => True) 1730000000 := by
  dsimp only [initFixedSpkBobE, eLet, v, Ext.wk, liftE2EExpr, lift_u32Lit, lift_ghostStateJoin,
    lift_sessionKeyPairGen, lift_spqrV1InitOp, liftVar]
  refine keok_mono (B := 0 + (0 + 600000 + (0 + 20027648 + 1705000000)))
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, hkeys])) ?_)
    (by norm_num)
  refine KEOK.letE
    (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
      (Q := fun _ _ => True) (Bq := 600000) hℓ (by norm_num) _ rfl rfl rfl _
      (KEOK.zeroWork_eq (B := 0) _ rfl)
      (fun _ x _ _ => ⟨xq17_sessionKeyPairGen_le S ℓ w Pt MP hWin x, trivial⟩)
      (fun _ _ _ _ _ _ => True.intro)) ?_
  refine KEOK.letE
    (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
      (Q := fun _ (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote) => bs.length ≤ 352000)
      (Bq := 20027648) hℓ (by norm_num) (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl rfl rfl _
      (KEOK.zeroWork_eq (B := 0) _ rfl)
      (fun _ x _ _ => ⟨xq17_spqrV1InitOp_le S ℓ w Pt MP hWin x, trivial⟩)
      (fun _ _ y _ _ hsy => pq_len_le_352000_of_sat_cap y hsy)) ?_
  refine keok_triv (B := 5000000 + 1700000000)
    (KEOK.ghostStateJoin (cap := 2 ^ 17) (epMax := 0) hWin (by norm_num) (a := _)
      (by simp [ExprOps, IsPureE2EOp]) ?_) (by norm_num)
  refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp])
    (fun ρ _ _ => by
      simp only [pureifyExpr, exprUnInl, exprFitsW,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval,
        _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io]
      exact ⟨trivial, u32Lit_fits hWin _, trivial, trivial, trivial,
        u32Lit_fits hWin _, trivial, fits_of_lt64 hWin (by norm_num), trivial,
        ⟨trivial, trivial, u32Lit_fits hWin _⟩, trivial, trivial⟩)
    (fun ρ hP _ => by
      cases ρ with | cons x ρ₀ =>
      simp only [Expr.eval, Env.get, envHd, envTl] at hP ⊢
      exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) hP.2)
    (fun ρ _ _ => by
      simp only [pureifyExpr, exprUnInl, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork,
        rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
        _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io]
      norm_num)

private theorem initFixedSpkAliceE_keok (hℓ : ℓ < 10 ^ 6)
    (_hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Γ : List (Ty (e2eSig ℓ))}
    {idsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)}
    {keysE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hids : isZeroWork (liftE2EExpr (Pt := Pt) idsE) = true)
    (hkeys : isZeroWork (liftE2EExpr (Pt := Pt) keysE) = true) :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM P
      (liftE2EExpr (Pt := Pt) (initFixedSpkAliceE idsE keysE)) (fun _ _ => True) 1730000000 := by
  dsimp only [initFixedSpkAliceE, eLet, eCaseOpt, v, Ext.wk, liftE2EExpr, lift_u32Lit,
    lift_ghostStateJoin, lift_sessionKeyPairGen, lift_spqrV1InitOp, lift_sessionRootCreateChain,
    liftVar]
  refine keok_mono
    (B := 0 + ((0 + 600000 + (0 + 600000 + (0 + 20027648))) + (0 + 839296 + 1705000000)))
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, hkeys])) ?_)
    (by norm_num)
  refine KEOK.letE
    (KEOK.pair
      (KEOK.fst (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
        (Q := fun _ _ => True) (Bq := 600000) hℓ (by norm_num) _ rfl rfl rfl _
        (KEOK.zeroWork_eq (B := 0) _ rfl)
        (fun _ x _ _ => ⟨xq17_sessionKeyPairGen_le S ℓ w Pt MP hWin x, trivial⟩)
        (fun _ _ _ _ _ _ => True.intro)))
      (KEOK.pair
        (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
          (Q := fun _ _ => True) (Bq := 600000) hℓ (by norm_num) _ rfl rfl rfl _
          (KEOK.zeroWork_eq (B := 0) _ rfl)
          (fun _ x _ _ => ⟨xq17_sessionKeyPairGen_le S ℓ w Pt MP hWin x, trivial⟩)
          (fun _ _ _ _ _ _ => True.intro))
        (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
          (Q := fun _ (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote) => bs.length ≤ 352000)
          (Bq := 20027648) hℓ (by norm_num) (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl rfl rfl _
          (KEOK.zeroWork_eq (B := 0) _ rfl)
          (fun _ x _ _ => ⟨xq17_spqrV1InitOp_le S ℓ w Pt MP hWin x, trivial⟩)
          (fun _ _ y _ _ hsy => pq_len_le_352000_of_sat_cap y hsy)))) ?_
  refine KEOK.caseOpt (Bbody := 1705000000)
    (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
      (Q := fun _ _ => True) (Bq := 839296) hℓ (by norm_num) _ rfl rfl rfl _
      (KEOK.zeroWork_eq (B := 0) _ rfl)
      (fun _ x _ _ => ⟨xq17_sessRcc_le S ℓ w Pt MP hWin x, trivial⟩)
      (fun _ _ _ _ _ _ => True.intro)) ?_ ?_
  · refine keok_triv (B := 5000000 + 1700000000)
      (KEOK.ghostStateJoin (cap := 2 ^ 17) (epMax := 0) hWin (by norm_num) (a := _)
        (by simp [ExprOps, IsPureE2EOp]) ?_) (by norm_num)
    refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp])
      (fun ρ _ _ => by
        simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, List.length_nil,
          _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval,
          _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io]
        exact ⟨trivial, u32Lit_fits hWin _, trivial, trivial, trivial,
          u32Lit_fits hWin _, trivial, fits_of_lt64 hWin (by norm_num),
          ⟨fits_of_lt64 hWin (by norm_num), trivial, fits_of_lt64 hWin (by norm_num)⟩, trivial,
          ⟨⟨trivial, ⟨trivial, u32Lit_fits hWin _⟩, trivial⟩, trivial,
            fits_of_lt64 hWin (by norm_num)⟩, trivial⟩)
      (fun ρ hP _ => by
        cases ρ with | cons x ρ₀ =>
        simp only [Expr.eval, Env.get, envHd, envTl] at hP ⊢
        exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) hP.1.2.2.2)
      (fun ρ _ _ => by
        simp only [pureifyExpr, exprUnInl, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork,
          rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
          _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io]
        norm_num)
  · refine keok_triv (B := 5000000 + 1700000000)
      (KEOK.ghostStateJoin (cap := 2 ^ 17) (epMax := 0) hWin (by norm_num) (a := _)
        (by simp [ExprOps, IsPureE2EOp]) ?_) (by norm_num)
    refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp])
      (fun ρ _ _ => by
        simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, List.length_nil,
          _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.eval,
          _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io]
        exact ⟨trivial, u32Lit_fits hWin _, trivial, trivial, trivial,
          u32Lit_fits hWin _, trivial, fits_of_lt64 hWin (by norm_num),
          ⟨fits_of_lt64 hWin (by norm_num), trivial, fits_of_lt64 hWin (by norm_num)⟩,
          ⟨trivial, trivial, u32Lit_fits hWin _⟩,
          ⟨⟨trivial, ⟨trivial, u32Lit_fits hWin _⟩, trivial⟩, trivial,
            fits_of_lt64 hWin (by norm_num)⟩, trivial⟩)
      (fun ρ hP _ => by
        rcases ρ with _ | ⟨_, _ | ⟨x, ρ₀⟩⟩
        simp only [Expr.eval, Env.get, envHd, envTl] at hP ⊢
        exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) hP.1.2.2.2)
      (fun ρ _ _ => by
        simp only [pureifyExpr, exprUnInl, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork,
          rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
          _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
          _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io]
        norm_num)

private theorem initFixedSpkGsE_keok (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Γ : List (Ty (e2eSig ℓ))}
    {idsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.IdKey CryptoVerification.E2E.Costed.IdKey)}
    {argE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.BV256
        (.prod (.prod (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)
          (.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256)) .bool))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hids : isZeroWork (liftE2EExpr (Pt := Pt) idsE) = true)
    (harg : isZeroWork (liftE2EExpr (Pt := Pt) argE) = true) :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM P
      (liftE2EExpr (Pt := Pt) (initFixedSpkGsE idsE argE)) (fun _ _ => True) 3500000000 := by
  dsimp only [initFixedSpkGsE, eLet, v, Ext.wk, liftE2EExpr]
  refine keok_mono (B := 0 + (1730000000 + 1730000000 + 0))
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, harg]))
      (keok_triv (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (keok_triv (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_) le_rfl)
        (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))) le_rfl))
    (by norm_num)
  · apply initFixedSpkAliceE_keok (S := S) (MP := MP) (Γ := _ :: Γ) hWin hℓ hPt <;> rfl
  · apply initFixedSpkBobE_keok (S := S) (MP := MP) (Γ := _ :: Γ) hWin hℓ hPt <;> rfl

end InitFixedSpk

/-! ## §4. Unified `bhE2EGuardE` Cost-Gated `AutoAbsIntV2` Certificate & `prepStartSpk_kindOK` -/

section GuardSection

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

private def fsSid1E (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool :=
  let ps : Var [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] _ := .zero
  eAny (min qStart (min b.q_total S.N_send_tot)) (drvInsts (.fst (v ps))) fun d =>
    e2eSidEqE (miSid (v d)) (.snd (v ps))

private def fsFindSendE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)) :=
  let ps : Var [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] _ := .zero
  eFind (min b.q_total S.N_send_tot) (mbSends (drvBase (.fst (v ps)))) fun sbh =>
    e2eSidEqE (.fst (v sbh)) (.snd (v ps))

private def fsFindBndE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) :
    Expr (e2eOps ℓ P C K decT encT)
      [Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))) :=
  guardFindBundleE (min b.q_total S.N_spk_tot)
    (mbBundles (drvBase (.fst (.var (.succ .zero)))))
    (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))

private def fsChkOpkE (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv),
        Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ,
        .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] .bool :=
  guardCheckPrinOpkE b.q_total (min b.q_total S.N_opk_tot)
    (drvBase (.fst (.var (.succ (.succ .zero)))))
    (.var .zero) (.fst (.snd (.var (.succ .zero))))

private def fsGuardInnerRaw (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) :=
  guardBodyRaw S ℓ P C K decT encT b qStart
    (fsSid1E S ℓ P C K decT encT b qStart) (fsFindSendE S ℓ P C K decT encT b)
    (fsFindBndE S ℓ P C K decT encT b) (fsChkOpkE S ℓ P C K decT encT b)

private def fsGuardInner (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :=
  liftE2EExpr (Pt := Pt) (fsGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
    MP.sp.encT b qStart)

private theorem fsGuardInner_pure (b : QueryBudget) (qStart : ℕ) :
    ExprOps IsPureE2EOp (fsGuardInner S ℓ Pt MP b qStart) := by
  refine exprOps_mono (fun o ho => ?_) _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
  · rcases o with (o | _) | _
    · exact trivial
    · exact ho.elim
    · exact ho.elim
  · simp [fsGuardInnerRaw, guardBodyRaw, fsSid1E, fsFindSendE, fsFindBndE, fsChkOpkE,
      guardFindBundleE, guardCheckPrinOpkE, guardOpkAvailableE, guardCorrOkE, bhBaseOpkOkE,
      e2eSidEqE, drvInsts, drvInstMeta, drvConsumedOpks, drvBase, drvCorrPrins, mbSends, mbBundles,
      mbPrins, mbOpks, miSid, miHdr, imRespPrin, imRespSpkIdx, imOpkId, bndSpkB, bndPqB, bndIkB,
      bndOpkB, hdrEkA, hdrSpkId, hdrPqId, optMapE, eLet, eCaseOpt, eCaseSum, eFind, eAny, v,
      e2ePureOp, ExprOps]

private theorem fsSid1_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (fsSid1E S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU .nil) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (fsSid1E S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart)) hP)
      BoolAbs.top PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have := hS.2.2.2.1; have := hS.2.2.2.2.1; have := hS.2.2.2.2.2
  have hqI : Fits w (min qStart (min b.q_total S.N_send_tot)) :=
    fits_mono (fits_mono hqF (min_le_left _ _)) (min_le_right _ _)
  dsimp only [fsSid1E, e2eSidEqE, drvInsts, miSid, eLet, eCaseSum, eAny, e2ePureOp, v, Ext.wk,
    Ext.refl, Ext.step, liftE2EExpr, liftE2EOp, liftPureOp, liftVar, pureifyExpr, exprUnInl, drvTy,
    e2eDrvStateTy, e2eModelInstTy, hdrT, sidT, CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    lemmas:=[@anyB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [guardOpHooks, guardOpVal, guardOpIo, guardOpCond, liftPureOp])
      apply fits_opFitsK_of_le40 hWin; omega)

private theorem fsFindSend_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (fsFindSendE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU .nil) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (fsFindSendE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b)) hP)
      (.any, psU.1.1.2.2.2.2) PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have := hS.2.2.2.1; have := hS.2.2.2.2.1; have := hS.2.2.2.2.2
  have hqSend : Fits w (min b.q_total S.N_send_tot) := fits_mono hqF (min_le_left _ _)
  dsimp only [fsFindSendE, e2eSidEqE, drvBase, mbSends, eLet, eCaseSum, eFind, e2ePureOp, v,
    Ext.wk, Ext.refl, Ext.step, liftE2EExpr, liftE2EOp, liftPureOp, liftVar, pureifyExpr,
    exprUnInl, drvTy, e2eDrvStateTy, Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    lemmas:=[@findB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [guardOpHooks, guardOpVal, guardOpIo, guardOpCond, liftPureOp])
      apply fits_opFitsK_of_le40 hWin; omega)

private theorem fsFindBnd_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (fsFindBndE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU.1.1.2.2.2.2 (.cons psU .nil)) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (fsFindBndE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b)) hP)
      (.any, psU.1.1.2.1.2.1) PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have hqSpk : Fits w (min b.q_total S.N_spk_tot) := fits_mono hqF (min_le_left _ _)
  dsimp only [fsFindBndE, guardFindBundleE, optMapE, eCaseOpt, eFind, eLet, drvBase, mbBundles,
    bndSpkB, bndPqB, hdrSpkId, hdrPqId, e2ePureOp, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr,
    liftE2EOp, liftPureOp, liftVar, pureifyExpr, exprUnInl, drvTy, e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBundleEntryTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    lemmas:=[@findB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [kindBaseAbs, shpBaseAbs, guardOpHooks, guardOpVal, guardOpIo, guardOpCond,
          kindPureOpWork, kindPureOpIo, liftPureOp, _root_.ReductionDsl.AtomicPureOp.cost,
          PNat.val_ofNat])
      (try simp only [Nat.add_eq, Nat.succ_eq_add_one])
      first
        | (apply fits_opFitsK_of_le40 hWin; omega)
        | (apply fits_opFitsK_of_hFio hFio; omega)
        | (apply fits_of_lt64 hWin; omega)
        | omega)

private theorem fsChkOpk_auto [BitCodec Pt] (hWin : RAMWordWindow w)
    {b : QueryBudget} {nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hP : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt)
      (fsChkOpkE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b))) :
    let psU := absValOfShp (enc := aEnc ℓ Pt)
      (.prod (drvTy S ℓ Pt) (sidT (ℓ := ℓ) (Pt := Pt) S))
      (tightShp _ (kindDrvShp S ℓ nIO nInst k (Pt := Pt)),
        codecShp 0 (sidT (ℓ := ℓ) (Pt := Pt) S))
    AutoExprOKRel w (aEnc ℓ Pt) (kindBaseAbs ℓ Pt) (costGateOpW ℓ w 27200 Pt)
      (.cons psU.1.1.2.1.2.1 (.cons psU.1.1.2.2.2.2 (.cons psU .nil))) RelTrue
      (pureifyExpr (liftE2EExpr (Pt := Pt)
        (fsChkOpkE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b)) hP)
      BoolAbs.top PostTrue 0 := by
  have := hS.1; have := hS.2.1; have := hS.2.2.1
  have hqOpk : Fits w (min b.q_total S.N_opk_tot) := fits_mono hqF (min_le_left _ _)
  dsimp only [fsChkOpkE, guardCheckPrinOpkE, bhBaseOpkOkE, drvBase, mbPrins, mbOpks, bndIkB,
    bndOpkB, eLet, eAny, eCaseOpt, e2ePureOp, v, Ext.wk, Ext.refl, Ext.step, liftE2EExpr,
    liftE2EOp, liftPureOp, liftVar, pureifyExpr, exprUnInl, drvTy, e2eDrvStateTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorBaseTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorPrinEntryTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorOpkEntryTy,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy, bundleT, hdrT, sidT,
    CryptoVerification.E2E.Costed.sidT,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT,
    CryptoVerification.E2E.Costed.FinT, CryptoVerification.E2E.Costed.PB,
    CryptoVerification.E2E.Costed.PU32, liftCtx, liftTy, absValOfShp, tightShp, tightB,
    kindDrvShp, kindUniformShp, codecShp, baseCap]
  auto_expr_v2 (guardOpHooks ℓ Pt) (guardOpHooks_sound ℓ w Pt hWin hPt)
    join:= (dsimp only [Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.AbsVal.join,
      BoolAbs.join, NatAbs.join, OptTag.join, kindBaseAbs, shpBaseAbs])
    lemmas:=[@anyB_cost0, @letE_cost0]
    leaf:= (
      (try dsimp only [kindBaseAbs, shpBaseAbs, guardOpHooks, guardOpVal, guardOpIo, guardOpCond,
          kindPureOpWork, kindPureOpIo, liftPureOp, _root_.ReductionDsl.AtomicPureOp.cost,
          PNat.val_ofNat])
      (try simp only [Nat.add_eq, Nat.succ_eq_add_one])
      first
        | (apply fits_opFitsK_of_le40 hWin; omega)
        | (apply fits_opFitsK_of_hFio hFio; omega)
        | (apply fits_of_lt64 hWin; omega)
        | omega)

private theorem fsGuardInner_keok [BitCodec Pt] {cap : ℕ} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (fun ρ₁ => Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
        (tightShp _ (kindDrvShp S ℓ nIO nInst k)) (envHd ρ₁).1)
      (fsGuardInner S ℓ Pt MP b qStart)
      (fun ρ₁ y => y = (fsGuardInner S ℓ Pt MP b qStart).eval ρ₁)
      (27200 * (fsGuardInner S ℓ Pt MP b qStart).cost) :=
  guardBody_keok hWin hS hqF hFio hPt _ _ _ _ (fsGuardInner_pure b qStart)
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [fsSid1E, e2eSidEqE, drvInsts, miSid, eLet, eCaseSum, eAny, v, e2ePureOp, ExprOps])
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [fsFindSendE, e2eSidEqE, drvBase, mbSends, eLet, eCaseSum, eFind, v, e2ePureOp, ExprOps])
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [fsFindBndE, guardFindBundleE, drvBase, mbBundles, bndSpkB, bndPqB, hdrSpkId, hdrPqId,
        optMapE, eLet, eCaseOpt, eFind, v, e2ePureOp, ExprOps])
    (by
      refine exprOps_mono (fun o ho => by rcases o with (o | _) | _ <;> [exact trivial; exact ho.elim; exact ho.elim])
        _ (exprOps_liftE2EExpr_pure (fun _ => True) _ ?_)
      simp [fsChkOpkE, guardCheckPrinOpkE, bhBaseOpkOkE, drvBase, mbPrins, mbOpks, bndIkB, bndOpkB,
        eLet, eAny, eCaseOpt, v, e2ePureOp, ExprOps])
    (fsSid1_auto (MP := MP) hWin hS hqF hPt _)
    (fsFindSend_auto (MP := MP) hWin hS hqF hPt _)
    (fsFindBnd_auto (MP := MP) hWin hS hqF hFio hPt _)
    (fsChkOpk_auto (MP := MP) hWin hS hqF hFio hPt _)

private theorem bhE2EGuardE_hit_mem {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nPrins nBundles nOpks nSends : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) {hit}
    (h : (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE).eval ρ = some hit) :
    (∃ sbh ∈ (σE.eval ρ).1.2.2.2, hit.1 = sbh.2.2) ∧
    (∃ e ∈ (σE.eval ρ).1.1, hit.2.1.1 = e.2) := by
  simp only [bhE2EGuardE, guardCheckPrinOpkE, eLet, eCaseOpt, eAny, eFind, drvInsts, drvBase,
    mbSends, mbPrins, bndIkB, v, Ext.wk, Expr.eval, Env.get] at h
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  rename_i sbh hsbh
  have hsbh_mem := List.mem_of_mem_take (List.mem_of_find?_eq_some hsbh)
  split at h; · exact absurd h (by simp)
  split at h; · exact absurd h (by simp)
  split at h
  · rename_i hchk; cases h
    simp only [Bool.and_eq_true, List.any_eq_true] at hchk
    obtain ⟨e, hmem_take, _, heq⟩ := hchk.1.1.1
    simp only [eval_e2ePureOp, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.eval,
      Expr.eval, Env.get, beq_iff_eq] at heq
    exact ⟨⟨sbh, hsbh_mem, rfl⟩, ⟨e, List.mem_of_mem_take hmem_take, heq.symm⟩⟩
  · exact absurd h (by simp)

private theorem bhE2EGuardE_hit_ik_lens [BitCodec Pt] {nIO nInst k : ℕ}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nPrins nBundles nOpks nSends : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hdrv : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k))
      ((liftE2EExpr (Pt := Pt) σE).eval ρ))
    {hit : (liftTy (Pt := Pt) (.prod hdrT (.prod bundleT
      (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv))))).denote}
    (h : (liftE2EExpr (Pt := Pt) (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE)).eval ρ =
      some hit) :
    hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17 := by
  obtain ⟨ρ0, rfl⟩ := exists_liftEnv (Pt := Pt) ρ
  rw [liftE2EExpr_eval] at h hdrv
  generalize hg : (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE).eval ρ0 = g at h
  cases g with
  | none => cases h
  | some hit0 =>
      obtain ⟨⟨sbh, hsbh, hhdr⟩, ⟨e, he, hikB⟩⟩ :=
        bhE2EGuardE_hit_mem qStart nPrins nBundles nOpks nSends σE sidE ρ0 hg
      cases h
      have h1 : Sat (aEnc ℓ Pt) (PB 32) (tightB (.pbytes 32) (500, 2 ^ 17))
          (liftVal (Pt := Pt) hit0).1.1 := by
        have hs := (hdrv.1.2.2.2.2 (liftVal (Pt := Pt) sbh) (List.mem_map_of_mem hsbh)).2.2.1
        have heq : (liftVal (Pt := Pt) hit0).1 = (liftVal (Pt := Pt) sbh).2.2 :=
          congrArg (liftVal (Pt := Pt)) hhdr
        rw [heq]; exact hs
      have h2 : Sat (aEnc ℓ Pt) (PB 32) (tightB (.pbytes 32) (500, 2 ^ 17))
          (liftVal (Pt := Pt) hit0).2.1.1 := by
        have hs := (hdrv.1.1.2 (liftVal (Pt := Pt) e) (List.mem_map_of_mem he)).2
        have heq : (liftVal (Pt := Pt) hit0).2.1.1 = (liftVal (Pt := Pt) e).2 :=
          congrArg (liftVal (Pt := Pt)) hikB
        rw [heq]; exact hs
      exact ⟨pbLen_le_of_sat_2p17 h1, pbLen_le_of_sat_2p17 h2⟩

private theorem bhE2EGuardE_eq_let_ren {Γ : List (Ty (e2eSig ℓ))} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)) :
    liftE2EExpr (Pt := Pt) (bhE2EGuardE (min qStart (min b.q_total S.N_send_tot)) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
      σE sidE) =
    .letE (.pair (liftE2EExpr (Pt := Pt) σE) (liftE2EExpr (Pt := Pt) sidE))
      ((fsGuardInner S ℓ Pt MP b qStart).renameM (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := Γ))) :=
  rfl

private theorem bhE2EGuardE_raw_eq_let_ren {Γ : List (Ty (e2eSig ℓ))} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)) :
    bhE2EGuardE (min qStart (min b.q_total S.N_send_tot)) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
      σE sidE =
    .letE (.pair σE sidE)
      ((fsGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart).renameM
        (fun ⦃_⦄ v => match v with | .zero => .zero | .succ v => nomatch v)) :=
  rfl

private theorem fsGuardInner_cost_le_act (b : QueryBudget) (qStart : ℕ) :
    (fsGuardInner S ℓ Pt MP b qStart).cost ≤ finishStartSpkHaltedClampedCostAct S b qStart := by
  have hbody := finishSpkWithPqrClampedBodyE_cost_eq (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
    (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart
  have h1 : (fsGuardInner S ℓ Pt MP b qStart).cost ≤
      (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart).cost := by
    have hL : (fsGuardInner S ℓ Pt MP b qStart).cost =
        (fsGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart).cost :=
      liftE2EExpr_cost _
    rw [hL]
    dsimp only [finishSpkWithPqrClampedBodyE, finishStartSpkGenE, eLet, eCaseOpt, v, Ext.wk]
    rw [bhE2EGuardE_raw_eq_let_ren (MP := MP) b qStart]
    simp only [Expr.cost, _root_.ReductionDsl.Expr.renameM_cost]; omega
  rw [hbody] at h1; unfold finishStartSpkHaltedClampedCostAct; omega

private theorem bhE2EGuardE_keok [BitCodec Pt] {cap : ℕ} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Γ : List (Ty (e2eSig ℓ))}
    {σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ)}
    {sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hσ0 : isZeroWork (liftE2EExpr (Pt := Pt) σE) = true)
    (hsid0 : isZeroWork (liftE2EExpr (Pt := Pt) sidE) = true)
    (hσSat : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k))
        ((liftE2EExpr (Pt := Pt) σE).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (bhE2EGuardE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
        (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot) σE sidE))
      (fun _ y => ∀ hit, y = some hit → hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17)
      (27200 * (fsGuardInner S ℓ Pt MP b qStart).cost) := by
  rw [bhE2EGuardE_eq_let_ren]
  refine keok_mono (B := 0 + 27200 * (fsGuardInner S ℓ Pt MP b qStart).cost)
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair (liftE2EExpr (Pt := Pt) σE)
      (liftE2EExpr (Pt := Pt) sidE)) (by simp [isZeroWork, hσ0, hsid0])) ?_) (by omega)
  refine keok_renameM
    (P := fun (ρ₁ : Env (liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])) =>
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) (envHd ρ₁).1)
    (P' := fun ρ₂ => P (envTl ρ₂) ∧ envHd ρ₂ =
      (Expr.pair (liftE2EExpr (Pt := Pt) σE) (liftE2EExpr (Pt := Pt) sidE)).eval (envTl ρ₂))
    (e := fsGuardInner S ℓ Pt MP b qStart)
    (Q := fun ρ₁ y => y = (fsGuardInner S ℓ Pt MP b qStart).eval ρ₁)
    (Q' := fun _ y => ∀ hit, y = some hit → hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17)
    (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt) (Γ := Γ))
    (fsGuardInner_keok (MP := MP) (b := b) (qStart := qStart) (nIO := nIO) (nInst := nInst)
      (k := k) hWin hS hqF hFio hPt) ?_
  intro ρ₂ ⟨hP, hpsEq⟩ hρ₂
  cases ρ₂ with | cons ps ρ₁ =>
  have hdrv₂ : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) ps.1 := by
    simp only [envHd, envTl, Expr.eval] at hpsEq ⊢; rw [hpsEq]; exact hσSat ρ₁ hP
  refine ⟨.cons ps .nil, hdrv₂, ⟨hρ₂.1, trivial⟩,
    (fun _ v => by cases v with | zero => rfl | succ v => cases v), fun y hy hit hh => ?_⟩
  have hEv : (liftE2EExpr (Pt := Pt) (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (bhE2EGuardE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
        (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
        (.fst (.var .zero)) (.snd (.var .zero)))).eval (.cons ps .nil) = some hit := by
    rw [bhE2EGuardE_eq_let_ren]
    change ((fsGuardInner S ℓ Pt MP b qStart).renameM
      (fsGuardRen (S := S) (ℓ := ℓ) (Pt := Pt)
        (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]))).eval
      (.cons (ps.1, ps.2) (.cons ps .nil)) = some hit
    rw [_root_.ReductionDsl.Expr.renameM_eval (fsGuardInner S ℓ Pt MP b qStart)
      (ρ₁ := .cons ps .nil) (fun _ v => by cases v with | zero => rfl | succ v => cases v), ← hy]
    exact hh
  exact bhE2EGuardE_hit_ik_lens _ _ _ _ _
    (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
    (.fst (.var .zero)) (.snd (.var .zero)) (.cons ps .nil) hdrv₂ hEv


end GuardSection

/-! ## §5. `finishStartSlotE`, `finishSpkWithPqrClampedBodyE`, & `finishStartCert_spec17_true` -/

section Assembly

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)

local notation "QC" => compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
local notation "QDOM" => (fun _ _ => True)

omit [DecidableEq Pt] in
private theorem finishStartSlotE_keok (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {Γ : List (Ty (e2eSig ℓ))}
    {guardHitE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod hdrT (.prod bundleT (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))))}
    {argsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod CryptoVerification.E2E.Costed.keyIndRT
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.BV256 (.opt .bool))))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (hg0 : isZeroWork (liftE2EExpr (Pt := Pt) guardHitE) = true)
    (ha0 : isZeroWork (liftE2EExpr (Pt := Pt) argsE) = true)
    (hik : ∀ ρ, P ρ →
      ((liftE2EExpr (Pt := Pt) guardHitE).eval ρ).2.1.1.length ≤ 2 ^ 17 ∧
      ((liftE2EExpr (Pt := Pt) guardHitE).eval ρ).2.2.1.1.length ≤ 2 ^ 17)
    (hkr : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt)) (tightShp _ (codecShp (2 ^ 17) _))
        ((liftE2EExpr (Pt := Pt) argsE).eval ρ).1 ∧
      Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt)) (tightShp _ (codecShp (2 ^ 17) _))
        ((liftE2EExpr (Pt := Pt) argsE).eval ρ).2.1) :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM P
      (liftE2EExpr (Pt := Pt) (finishStartSlotE guardHitE argsE)) (fun _ _ => True) 3800000000 := by
  dsimp only [finishStartSlotE, hdrOpkId, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrIkA,
    bndIkB, eLet, eCaseOpt, v, Ext.wk, liftE2EExpr, lift_idKeyOfPbytes, liftVar]
  refine keok_mono (B := 0 + (2 ^ 27 + 3650000000))
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hg0, ha0])) ?_)
    (by norm_num)
  refine KEOK.caseOpt (Bbody := 3650000000)
    (KEOK.conseq (extractDrKey32E_keok (S := S) (MP := MP) (hWin := hWin)
        (.fst (.snd (.var .zero))) rfl)
      (fun ρ' ⟨hP, hpEq⟩ _ => by
        cases ρ' with | cons p ρ₀ =>
        simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr, liftVar] at hpEq ⊢
        rw [hpEq]; exact (hkr ρ₀ hP).1)
      (fun _ _ _ _ _ => trivial) le_rfl)
    (KEOK.zeroWork (B := 3650000000) .none rfl (fun _ _ => trivial)) ?_
  refine KEOK.caseOpt (Bbody := 3580000000)
    (KEOK.conseq (extractSpkSk32E_keok (S := S) (MP := MP) (hWin := hWin)
        (.fst (.snd (.snd (.var (.succ .zero))))) rfl)
      (fun ρ' ⟨⟨hP, hpEq⟩, _⟩ _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨p, ρ₀⟩⟩
        simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr, liftVar] at hpEq ⊢
        rw [hpEq]; exact (hkr ρ₀ hP).2)
      (fun _ _ _ _ _ => trivial) (by norm_num))
    (KEOK.zeroWork (B := 3580000000) .none rfl (fun _ _ => trivial)) ?_
  have hidWork : ∀ (bs : List UInt8), bs.length ≤ 2 ^ 17 →
      rkPureOpW ℓ Pt w .idKeyOfPbytes bs ≤ 30000000 ∧
      Fits w (16 * w * ((atomicPureOps ℓ Pt).ioW .idKeyOfPbytes bs + 1)) := by
    intro bs hbs
    have hw64 : 64 ≤ w := hWin.1; have hw192 : w ≤ 192 := hWin.2
    have hio : (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes bs = (bs.length + 31) / 32 + 1 + 2 := rfl
    have hdiv : (bs.length + 31) / 32 ≤ 2 ^ 12 + 1 := by omega
    refine ⟨?_, fits_of_lt64 hWin (by rw [hio]; nlinarith)⟩
    dsimp only [rkPureOpW, Computational.Proofs.WordRAM.Compile.CompMFTable.compSz,
      _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cost,
      _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io, _root_.ReductionDsl.AtomicSort.io]
    omega
  have hidValFit : ∀ k : CryptoGames.LibsignalSession.IdentityKey,
      ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod .idKeyOfPbytes) k := fun k =>
    fits_of_lt64 hWin (by change (BitCodec.encode k).length < 2 ^ 64; rw [encode_idKey_len]; norm_num)
  refine keok_triv (B := 80000000 + ((0 + (0 + (0 + (0 + (0 + (0 + 3500000000)))))) + 0))
    (KEOK.letE (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (KEOK.pure _ (by simp [ExprOps, IsPureE2EOp])
        (fun ρ h _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨p, ρ₀⟩⟩⟩
          have hpEq := h.1.1.2; simp only [envHd, envTl, Expr.eval] at hpEq; subst hpEq
          have ⟨h1, h2⟩ := hik ρ₀ h.1.1.1
          simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, Env.get]
          exact ⟨⟨⟨trivial, hidValFit _, (hidWork _ h1).2⟩,
            ⟨trivial, hidValFit _, (hidWork _ h2).2⟩⟩, trivial, trivial, trivial, trivial⟩)
        (fun _ _ _ => trivial)
        (fun ρ h _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨p, ρ₀⟩⟩⟩
          have hpEq := h.1.1.2; simp only [envHd, envTl, Expr.eval] at hpEq; subst hpEq
          have ⟨h1, h2⟩ := hik ρ₀ h.1.1.1
          have w1 := (hidWork _ h1).1; have w2 := (hidWork _ h2).1
          simp only [pureifyExpr, exprUnInl, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork,
            Expr.eval, Env.get]; omega))
      (keok_triv (KEOK.some (KEOK.pair
        (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
          (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
            (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
              (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
                (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
                  (KEOK.caseOpt (Bbody := 3500000000)
                    (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
                    (KEOK.zeroWork (Q := fun _ _ => True) (B := 3500000000) .none rfl (fun _ _ => trivial))
                    (keok_triv (KEOK.some (Qa := fun _ _ => True) ?_) le_rfl)))))))
        (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial)))) le_rfl))
    (by norm_num)
  apply initFixedSpkGsE_keok (S := S) (MP := MP) (Γ := _ :: _ :: _ :: _ :: _ :: Γ) hWin hℓ hPt <;> rfl

omit [DecidableEq Pt] in
private theorem finishSpkWithPqrClampedBodyE_keok (hℓ : ℓ < 10 ^ 6) {b : QueryBudget} {qStart nIO qTot : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total)
    (hF1 : Fits w (min qStart (min b.q_total S.N_send_tot) + 1))
    (hFio : Fits w (w * (nIO + 2 ^ 20))) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)])
      (fun ρ₁ =>
        Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
          (tightShp _ (kindDrvShp S ℓ nIO qTot qTot)) (envHd ρ₁).2.1 ∧
        Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt)) (tightShp _ (codecShp (2 ^ 17) _))
          (envHd ρ₁).2.2.2.1 ∧
        Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt)) (tightShp _ (codecShp (2 ^ 17) _))
          (envHd ρ₁).2.2.2.2.1)
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (finishSpkWithPqrClampedBodyE b qStart))
      (fun _ _ => True) (27200 * (fsGuardInner S ℓ Pt MP b qStart).cost + 4000000000) := by
  dsimp only [finishSpkWithPqrClampedBodyE, liftE2EExpr]
  refine keok_triv (B := (0 + (27200 * (fsGuardInner S ℓ Pt MP b qStart).cost + 3800000000)) + (2 ^ 27 + 0))
    (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_) (by omega)
  · dsimp only [finishStartSpkGenE, eLet, eCaseOpt, v, Ext.wk, liftE2EExpr]
    refine KEOK.letE (Qb := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) (.pair (.pair _ _) _) rfl) ?_
    refine KEOK.caseOpt (Bbody := 3800000000)
      (a := liftTy (Pt := Pt) (.prod hdrT (.prod bundleT
        (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))))
      (Qe := fun _ y => ∀ hit, y = some hit → hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17)
      ?_ (KEOK.zeroWork (B := 3800000000) _ rfl (fun _ _ => trivial)) ?_
    · refine bhE2EGuardE_keok (MP := MP) (b := b) (qStart := qStart) (nIO := nIO) (nInst := qTot)
        (k := qTot) (Γ := _ :: [spkBodyArgTy S ℓ]) hWin hS hqF hFio hPt rfl rfl ?_
      intro ρ' ⟨⟨hdrv, _, _⟩, hpEq⟩
      rcases ρ' with _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩
      simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr, liftVar] at hpEq ⊢
      rw [hpEq]; exact hdrv
    · refine KEOK.caseOpt (Bbody := 0) (Qe := fun _ _ => True) ?_
        (KEOK.zeroWork (B := 0) _ rfl (fun _ _ => trivial)) ?_
      · refine finishStartSlotE_keok (S := S) (MP := MP) (Γ := _ :: _ :: [spkBodyArgTy S ℓ]) hWin hℓ hPt rfl rfl
          (fun ρ h => by rcases ρ with _ | ⟨hit, _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩⟩; exact h.2 hit rfl)
          (fun ρ h => ⟨by
            rcases ρ with _ | ⟨hit, _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩⟩
            have h1 := h.1.1.2.1; have hpEq := h.1.2
            simp only [Expr.eval, envHd, envTl] at hpEq ⊢; rw [hpEq]; exact h1,
            by
            rcases ρ with _ | ⟨hit, _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩⟩
            have h2 := h.1.1.2.2; have hpEq := h.1.2
            simp only [Expr.eval, envHd, envTl] at hpEq ⊢; rw [hpEq]; exact h2⟩)
      · dsimp only [drvSetInstsAndMetaE, listSnocE, eLet, v, Ext.wk, drvBase, drvCorrPrins,
          drvRevSpks, Computational.Proofs.E2E.Dsl.StartAndExtSmAux.drvRevAndConsumed,
          drvInsts, drvInstMeta, liftE2EExpr]
        refine KEOK.pure _ (by simp [ExprOps])
          (fun _ _ _ => by
            simp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, List.length_nil]
            repeat (first | exact hF1 | exact fits_of_lt64 hWin (by norm_num) | exact trivial | constructor))
          (fun _ _ _ => trivial)
          (fun _ _ _ => by
            simp [pureifyExpr, exprUnInl, Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork])
  · refine KEOK.caseOpt (Bbody := 0) (Qe := fun _ _ => True) ?_
      (KEOK.zeroWork (B := 0) .none rfl (fun _ _ => trivial))
      (KEOK.zeroWork (B := 0) _ rfl (fun _ _ => trivial))
    refine KEOK.conseq (extractDrKey32E_keok (S := S) (MP := MP) (hWin := hWin)
        (Γ := [spkBodyArgTy S ℓ]) (.fst (.snd (.snd (.snd (.var .zero))))) rfl)
      (fun ρ hP _ => by cases ρ with | cons x _ => exact hP.2.1)
      (fun _ _ _ _ _ => trivial) le_rfl

omit [DecidableEq Pt] in
private theorem initKemFailSessionTrackE2EE_keok (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop} :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM P
      (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.var .zero))
      (fun _ _ => True) 1220000000 := by
  have hNeg := spqrQryOK_negInit_xq17_sharp S ℓ w Pt MP hWin
  dsimp only [initKemFailSessionTrackE2EE, initKemTrackE2EE]
  refine keok_triv
    (KEOK.pair
      (KEOK.letE (Qb := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) (.var .zero) rfl)
        (keok_triv (KEOK.pair (u64_keok (S := S) (MP := MP) (hWin := hWin) (cap := 2 ^ 17) (qc := QC)
            (Q_dom := QDOM))
          (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) (.inl .unit) rfl (fun _ _ => trivial))
            (KEOK.pair
              (KEOK.pair
                (braid_keok (S := S) (MP := MP) (hWin := hWin) (cap := 2 ^ 17) (qc := QC)
                  (Q_dom := QDOM) hℓ (by norm_num) hNeg (by norm_num) true)
                (braid_keok (S := S) (MP := MP) (hWin := hWin) (cap := 2 ^ 17) (qc := QC)
                  (Q_dom := QDOM) hℓ (by norm_num) hNeg (by norm_num) false))
              (KEOK.zeroWork (Q := fun _ _ => True) (B := 0)
                (.pair .nil (.pair (.pair (.tconst (.nat 0)) (.tconst (.nat 0))) .none)) rfl
                (fun _ _ => trivial))))) le_rfl))
      (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) .nil rfl (fun _ _ => trivial))) ?_
  unfold trkArgC trkLitC; norm_num

omit [DecidableEq Pt] in
private theorem e_fs_keok (hℓ : ℓ < 10 ^ 6) {b : QueryBudget} {nIO qStart qTot : ℕ}
    (hS : SetupFits32 S) (hqF1 : Fits w (min b.q_on b.q_total + 1))
    (hFio : Fits w (w * (nIO + 2 ^ 20))) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM (EnvSat (aEnc ℓ Pt) (ε_fs S ℓ (Pt := Pt) nIO qTot))
      (e_fs S ℓ Pt MP b qStart) (fun _ _ => True)
      (27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000) := by
  have hqF : Fits w (onlineClampedBudget b).q_total := fits_mono hqF1 (Nat.le_succ _)
  have hF1 : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot) + 1) :=
    fits_mono hqF1 (Nat.succ_le_succ (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hCost : 27200 * (fsGuardInner S ℓ Pt MP (onlineClampedBudget b) qStart).cost ≤
      27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart :=
    Nat.mul_le_mul_left 27200 (fsGuardInner_cost_le_act (MP := MP) (onlineClampedBudget b) qStart)
  dsimp only [e_fs, finishStartSpkHaltedClampedE]
  refine keok_triv
    (KEOK.letE (Qb := fun _ _ => True) (KEOK.zeroWork_eq (B := 0) (.fst .v4) rfl)
      (KEOK.letE (Qb := fun _ _ => True)
        (KEOK.liftLet1
          (KEOK.zeroWork_eq (B := 0) (.pair (wk1E _) (.pair _ (.pair (wk1E _) (.pair (wk1E _)
            (.pair (wk1E _) (wk1E _)))))) rfl)
          (KEOK.conseq
            (finishSpkWithPqrClampedBodyE_keok (MP := MP) (b := onlineClampedBudget b)
              (qStart := qStart) (nIO := nIO) (qTot := qTot) hWin hℓ hS hqF hF1 hFio hPt)
            (fun ρ₁ ⟨ρ', ⟨hEnv, hShEq⟩, hArgEq⟩ _ => by
              rcases ρ₁ with _ | ⟨arg, _⟩
              rcases ρ' with _ | ⟨sh, _ | ⟨ac, _ | ⟨kr2, _ | ⟨kr1, _ | ⟨ij, _ | ⟨ss, _⟩⟩⟩⟩⟩⟩
              simp only [envHd, envTl, Expr.eval, Env.get, wk1E, Expr.v4, Expr.v2, Expr.v1,
                Expr.v0] at hArgEq hShEq ⊢
              rw [hArgEq, hShEq]
              dsimp only [Expr.renameM, Expr.eval, Env.get]
              have hDrvEq : kindDrvShpK S ℓ nIO qTot (Pt := Pt) = kindDrvShp S ℓ nIO qTot qTot := by
                unfold kindDrvShpK kindDrvShp; simp
              have hD := hEnv.2.2.2.2.1.1.1
              dsimp only [tightShp, kindReachShp] at hD; rw [hDrvEq] at hD
              exact ⟨hD, hEnv.2.2.1, hEnv.2.1⟩)
            (fun _ _ _ _ _ => trivial) le_rfl)
          (fun _ _ _ _ _ _ => trivial))
        (KEOK.caseOpt (Bbody := 1220000000)
          (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) (.fst (.fst (.var .zero))) rfl (fun _ _ => trivial))
          (KEOK.zeroWork (Q := fun _ _ => True) (B := 1220000000) _ rfl (fun _ _ => trivial))
          (keok_mono (B' := 1220000000) (KEOK.caseOpt (Bbody := 1220000000)
            (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) (.snd (.var (.succ .zero))) rfl (fun _ _ => trivial))
            (KEOK.zeroWork (Q := fun _ _ => True) (B := 1220000000) _ rfl (fun _ _ => trivial))
            (keok_triv (B' := 1220000000) (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
              (KEOK.pair (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
                (KEOK.snocAtomic _ hF1 (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))
                  (initKemFailSessionTrackE2EE_keok (S := S) (MP := MP) hWin hℓ)))) (by norm_num))) (by norm_num)))))
    (by omega)

end Assembly

/-- **Direct `FinishStartCert` at `compKindQueryCode17` (`Q_dom := True`)**, superseding
`AutoCompHaltedKindFs` and `AutoCompHaltedKindPrepStart`. -/
theorem finishStartCert_spec17_true
    (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (b : QueryBudget) (nIO qStart qTot : ℕ)
    (hS : SetupFits32 S) (hq144 : qTot ≤ 2 ^ 144)
    (hqF1 : Fits w (min b.q_on b.q_total + 1)) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hℓ : ℓ < 10 ^ 6) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    FinishStartCert S ℓ w (2 ^ 17) Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      b nIO qStart qTot
      (27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000) :=
  finishStart_keok_of_hwalk (hWin := hWin) hS hq144 le_rfl
    (e_fs_keok (MP := MP) (b := b) (nIO := nIO) (qStart := qStart) (qTot := qTot)
      hWin hℓ hS hqF1 hFio hPt)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Fs
