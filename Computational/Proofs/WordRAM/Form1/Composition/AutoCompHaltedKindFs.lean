/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`FinishStartCert`, `compKindQueryCode17`, `finishStartSpkHaltedClampedCostAct`, `SetupFits32` in exported signature)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKSome
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Direct Compositional `FinishStartCert` Closer (`AutoCompHaltedKindFs`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Directly proves
`finishStartCert_spec17_true` for `e_fs = finishStartSpkHaltedClampedE ...` at budget
`27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000` by
composing `KEOK` directly along the modular E2E sub-expressions (`bhE2EGuardE`, `extractDrKey32E`,
`extractSpkSk32E`, `initFixedSpkBobE`, `initFixedSpkAliceE`, `initFixedSpkGsE`,
`finishStartSlotE`, `finishStartSpkGenE`, `finishSpkWithPqrClampedBodyE`,
`initKemFailSessionTrackE2EE`, `finishStartSpkHaltedClampedE`), superseding the 56-file manual
`fsTree`/`gWalk` cut-tree chain.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindFs

open scoped BigOperators
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp B BV256 Env Expr FinT GhostStT IdKey Ops PB PK Sig Ty U32 Var
  atomicE2EOps atomicPureOps atomicSig bits bits_mono drRecvChainT drSenderChainT ghostPartsT
  keyIndRT sidT)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (castExprTy drvBitE drvTy
  finishSpkWithPqrClampedBodyE finishStartSpkHaltedClampedE initKemFailSessionTrackE2EE
  initKemTrackE2EE initV1BraidStE2EE liftE2EExpr liftE2EExpr_cost liftE2EExpr_eval liftE2EOp
  liftLet1E liftPureOp sessHTy snocAtomicE spkBodyArgTy wk1E)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bndIkB bndOpkB bndPqB bndSpkB eAny eCaseOpt
  eCaseSum eFind eLet hdrEkA hdrIkA hdrOpkId hdrPqId hdrSpkId optMapE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin (finishSpkWithPqrClampedBodyE_cost_eq
  finishStartSpkHaltedClampedCostAct)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhBaseOpkOkE bhE2EGuardE drvBase drvConsumedOpks
  drvCorrPrins drvInstMeta drvInsts drvRevSpks drvSetInstsAndMetaE e2eSidEqE extractDrKey32E
  extractSpkSk32E finishStartSlotE finishStartSpkGenE guardCheckPrinOpkE guardCorrOkE
  guardFindBundleE guardOpkAvailableE imOpkId imRespPrin imRespSpkIdx initFixedSpkAliceE
  initFixedSpkBobE initFixedSpkGsE listSnocE mbBundles mbOpks mbPrins mbSends miHdr miSid)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp eval_e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftEnv liftTy
  liftVal)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed initV1BraidStE)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2EPureOp bundleT
  hdrT)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (encode_idKey_len)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (opCapL)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (exists_liftEnv
  exprOps_mono fits_of_lt64 sessDomSer_noNat_time_le xq17_static_t24_le)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (KEOK.liftLet1
  KEOK.snocAtomic KEOK.tabledSimple KEOK.zeroWork KEOK.zeroWork_eq PureBnd PureBnd.and
  PureBnd.appendL PureBnd.caseSum PureBnd.conseq PureBnd.cons PureBnd.eqN PureBnd.fst
  PureBnd.idKeyOfPbytes PureBnd.ite PureBnd.mono PureBnd.nat PureBnd.pair PureBnd.pbytesLen32
  PureBnd.pbytesToBv256 PureBnd.snd PureBnd.some PureBnd.toKEOK PureBnd.toKEOK_post PureBnd.u32Lit
  PureBnd.zeroWork isZeroWork)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq
  KEOK.ghostStateJoin KEOK.renExpr atomicPureOpE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartCert (e_fs ε_fs
  finishStart_keok_of_hwalk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (braid_keok trkArgC
  trkLitC u64_keok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (FinishStartCert)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj (KEOK.fst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKSome (KEOK.some)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (codecShp sat_sid)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart (bits_le32
  exprOps_liftE2EExpr_pure exprOps_pureifyExpr_of finEq_ok finVal_ok finVal_shp fits_of_le40
  lift_finEq lift_finVal lift_pbytesEq lift_pu32Eq lift_pu32OfNat lift_pu32ToNat pbytesEq_ok psH
  psP_bik psP_bopk psP_c1 psP_c2 psP_c3 psP_c4 psP_d1 psP_d2 psP_d3 psS_bPq psS_bSpk psS_sPq
  psS_sSpk psSeg_hdrEk psShp pu32Eq_ok pu32OfNat_ok pu32ToNat_ok sat_tightShp tightB tightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindDrvShpK kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.caseOpt KEOK.letE
  KEOK.pair compKindQueryCode17 kindDrvShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
  (spqrQryOK_negInit_xq17_sharp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessLeafCap sessPureHooks sessPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (ghostJoinPartsShpW)

/-! ## §0. Inline Unconditional `XQ17` Witnesses (`.sessionKeyPairGen`, `.spqrV1InitOp`, `.sessionRootCreateChain`) -/

section InlineQryWitnesses

open Computational.Proofs.ReductionDsl.OpQuery (liftIface withOpQ)
open Computational.Proofs.ReductionDsl.OpQuery.Iface (addRest)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRawTbl modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CompMFTable (encode_publicKey_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS e2eOpGuardCap e2eOpRawExt
  e2eOpSer e2eOpSer_bits layKB layK_sLay_le sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits)

private theorem xq17_liftE2E_sessionKeyPairGen_of_le (S : Setup) (ℓ w : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {WKpg : ℕ}
    (hBq : 600000 ≤ WKpg)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨liftE2EOp (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr .sessionKeyPairGen)), rfl⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨liftE2EOp (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr .sessionKeyPairGen)), rfl⟩)) x + 6 ≤
      WKpg := by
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
  rw [hcap, hraw] at h
  dsimp only [liftE2EOp]
  exact (by omega : _ ≤ 600000).trans hBq

private theorem xq17_spqrV1InitOp_uncond_of_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {BqV1 : ℕ}
    (hBq : 20027648 ≤ BqV1)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrV1InitOp))), rfl⟩)) x + 6 ≤ BqV1 := by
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
    clear hb1
    generalize (sessOpTagBits (.spqr .spqrV1InitOp)).length = tlen at htag ⊢
    omega
  have hcap : e2eOpGuardCap ℓ (.inr (.inr (.inr (.inl .spqrV1InitOp))) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) = 65536 := by
    change 2 ^ 16 = 65536; norm_num
  have hraw : e2eOpRawExt ℓ (.inr (.inr (.inr (.inl .spqrV1InitOp))) :
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) 0 = 131072 := by
    change 2 ^ 17 = 131072; norm_num
  clear hb hpf htag
  rw [hcap, hraw] at h
  exact (by omega : _ ≤ 20027648).trans hBq

private theorem xq17_sessRcc_uncond_of_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {WRcc : ℕ}
    (hBq : 839296 ≤ WRcc)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨.inr (.inr (.inl .sessionRootCreateChain)), rfl⟩))).denote) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨.inr (.inr (.inl .sessionRootCreateChain)), rfl⟩)) x + 6 ≤ WRcc := by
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
  rw [hcap, hraw] at h
  exact (by omega : _ ≤ 839296).trans hBq

end InlineQryWitnesses

/-! ## §1. Semantic Shape & Guard-Hit Helpers -/

section LiftOpEqs
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem lift_pbytesLen32 {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.pbytesLen 32).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.pbytesLen 32) a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (.pbytesLen 32))) (liftE2EExpr a) := rfl

private theorem lift_pbytesToBv256 {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (E2EPureOp.pbytesToBv256.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .pbytesToBv256 a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl .pbytesToBv256)) (liftE2EExpr a) := rfl

private theorem lift_idKeyOfPbytes {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (E2EPureOp.idKeyOfPbytes.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .idKeyOfPbytes a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl .idKeyOfPbytes)) (liftE2EExpr a) := rfl

private theorem lift_u32Lit (v : BitVec 32) {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.u32Lit v).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.u32Lit v) a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (.u32Lit v))) (liftE2EExpr a) := rfl

private theorem lift_ghostStateJoin {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ (E2EPureOp.ghostStateJoin.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .ghostStateJoin a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl .ghostStateJoin)) (liftE2EExpr a) := rfl

private theorem lift_sessionKeyPairGen {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ
      (CryptoVerification.E2E.Costed.E2ECryptoOp.sessionKeyPairGen.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2eCryptoOp .sessionKeyPairGen a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inr (.inr (.inl .sessionKeyPairGen)))
        (liftE2EExpr a) := rfl

private theorem lift_spqrV1InitOp {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ
      (CryptoVerification.E2E.Costed.E2ECryptoOp.spqrV1InitOp.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2eCryptoOp .spqrV1InitOp a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inr (.inr (.inr (.inl .spqrV1InitOp))))
        (liftE2EExpr a) := rfl

private theorem lift_sessionRootCreateChain {Γ : List (Ty (e2eSig ℓ))}
    (a : Expr (e2eOps ℓ P C K decT encT) Γ
      (CryptoVerification.E2E.Costed.E2ECryptoOp.sessionRootCreateChain.dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2eCryptoOp .sessionRootCreateChain a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inr (.inr (.inl .sessionRootCreateChain)))
        (liftE2EExpr a) := rfl

end LiftOpEqs

section Helpers

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

private theorem pbLen_le_of_sat_2p17 {s₁ : ℕ} {x : (PB (ℓ := ℓ) (Pt := Pt) 32).denote}
    (h : Sat (aEnc ℓ Pt) (PB (ℓ := ℓ) (Pt := Pt) 32) (s₁, 2 ^ 17) x) :
    x.length ≤ 2 ^ 17 := by
  have h2 : (aEnc ℓ Pt (.pbytes 32) x).length ≤ 2 ^ 17 := h.2
  rw [aEnc_pbytes_length] at h2
  omega

private theorem sat_sum_inr_val {a b : Ty (atomicSig ℓ Pt)} {sa : Shp a} {sb : Shp b}
    {x : (Ty.sum a b).denote} {y : b.denote}
    (hx : Sat (aEnc ℓ Pt) (.sum a b) (sa, sb) x) (h : x = Sum.inr y) :
    Sat (aEnc ℓ Pt) b sb y := by
  subst h; exact hx

private theorem sat_sum_inr {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {sa : Shp a} {sb : Shp b}
    {ρ : Env (.sum a b :: Γ)} {y : b.denote}
    (hx : Sat (aEnc ℓ Pt) (.sum a b) (sa, sb) (envHd ρ))
    (h : (Expr.var (O := O) Var.zero).eval ρ = Sum.inr y) :
    Sat (aEnc ℓ Pt) b sb y := by
  cases ρ with | cons x _ => dsimp only [Expr.eval, Env.get, envHd] at hx h; subst h; exact hx

private theorem sat_sum_inl {O : Ops (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b : Ty (atomicSig ℓ Pt)} {sa : Shp a} {sb : Shp b}
    {ρ : Env (.sum a b :: Γ)} {y : a.denote}
    (hx : Sat (aEnc ℓ Pt) (.sum a b) (sa, sb) (envHd ρ))
    (h : (Expr.var (O := O) Var.zero).eval ρ = Sum.inl y) :
    Sat (aEnc ℓ Pt) a sa y := by
  cases ρ with | cons x _ => dsimp only [Expr.eval, Env.get, envHd] at hx h; subst h; exact hx

private theorem keok_mono {S : Setup} {w cap : ℕ} {MP : ModelPrimArgs ℓ Pt}
    {hWin : RAMWordWindow w}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
      (hwPos hWin)).Tag,
      ((Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B' :=
  KEOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ hq => hq) hB

private theorem keok_triv {S : Setup} {w cap : ℕ} {MP : ModelPrimArgs ℓ Pt}
    {hWin : RAMWordWindow w}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
      (hwPos hWin)).Tag,
      ((Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) B' :=
  KEOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ _ => trivial) hB

private theorem pq_len_le_352000_of_sat_cap {s₁ : ℕ} (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) 32) (s₁, 2 ^ 16) bs) :
    bs.length ≤ 352000 := by
  have h2 : (aEnc ℓ Pt (.bytes 32) bs).length ≤ 2 ^ 16 := h.2
  rw [aEnc_bytes_length] at h2
  omega

private theorem sat_ghostJoinPartsShpW_zero
    (isB : Bool) (ver : (U32 (ℓ := ℓ) (Pt := Pt)).denote)
    (locId : (IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (remId? : Option (IdKey (ℓ := ℓ) (Pt := Pt)).denote)
    (rk : (BV256 (ℓ := ℓ) (Pt := Pt)).denote)
    (prevCtr : (U32 (ℓ := ℓ) (Pt := Pt)).denote) (pend : Bool)
    (cEps : List ℕ) (sc? : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (rcs : List (drRecvChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pq : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hcl : cEps.length ≤ 5) (hce : ∀ e ∈ cEps, e ≤ 0)
    (hrl : rcs.length ≤ 5) (hrc : ∀ rc ∈ rcs, rc.2.2.length ≤ 2000)
    (hpq : pq.length ≤ 352000) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW 0)
      (isB, ver, locId, remId?, rk, prevCtr, pend, 0, cEps, sc?, rcs, pq) := by
  dsimp only [ghostPartsT, drRecvChainT, drSenderChainT, PK, IdKey, BV256, U32, B,
    ghostJoinPartsShpW, Sat, atomicSig]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, trivial, le_rfl, ⟨hcl, hce⟩, ?_, ⟨hrl, ?_⟩, ?_⟩
  · exact ⟨le_rfl, by change (BitCodec.encode ver).length ≤ 32; rw [encode_bv_length]⟩
  · exact ⟨le_rfl, by change (BitCodec.encode locId).length ≤ 256; rw [encode_idKey_len]⟩
  · cases remId? with
    | none => exact trivial
    | some r => exact ⟨le_rfl, by change (BitCodec.encode r).length ≤ 256; rw [encode_idKey_len]⟩
  · exact ⟨le_rfl, by change (BitCodec.encode rk).length ≤ 256; rw [encode_bv_length]⟩
  · exact ⟨le_rfl, by change (BitCodec.encode prevCtr).length ≤ 32; rw [encode_bv_length]⟩
  · cases sc? with
    | none => exact trivial
    | some sc =>
        obtain ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩ := sc
        refine ⟨⟨⟨le_rfl, by change (BitCodec.encode pub).length ≤ 256; rw [pk_len]⟩,
                 ⟨le_rfl, by change (BitCodec.encode priv).length ≤ 256; rw [encode_bv_length]⟩⟩,
                ⟨⟨le_rfl, by change (BitCodec.encode ck).length ≤ 256; rw [encode_bv_length]⟩,
                 ⟨le_rfl, by change (BitCodec.encode idx).length ≤ 32; rw [encode_bv_length]⟩⟩⟩
  · intro rc hmem
    have hmk := hrc rc hmem
    obtain ⟨pub, ⟨ck?, mks⟩⟩ := rc
    refine ⟨⟨le_rfl, by change (BitCodec.encode pub).length ≤ 256; rw [pk_len]⟩, ?_,
      ⟨hmk, fun m _ => ⟨⟨le_rfl, by change (BitCodec.encode m.1).length ≤ 256; rw [encode_bv_length]⟩,
        ⟨le_rfl, by change (BitCodec.encode m.2).length ≤ 32; rw [encode_bv_length]⟩⟩⟩⟩
    cases ck? with
    | none => exact trivial
    | some ck =>
        exact ⟨⟨le_rfl, by change (BitCodec.encode ck.1).length ≤ 256; rw [encode_bv_length]⟩,
          ⟨le_rfl, by change (BitCodec.encode ck.2).length ≤ 32; rw [encode_bv_length]⟩⟩
  · refine ⟨?_, ?_⟩
    · change (pq.length + 31) / 32 ≤ 11000; omega
    · change (aEnc ℓ Pt (.bytes 32) pq).length ≤ 9 * 352000 + 1
      rw [aEnc_bytes_length]; omega

private theorem sat_ghostJoinPartsShpW_zero_of_proj
    (x : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hx7 : x.2.2.2.2.2.2.2.1 = 0)
    (hcl : x.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hce : ∀ e ∈ x.2.2.2.2.2.2.2.2.1, e ≤ 0)
    (hrl : x.2.2.2.2.2.2.2.2.2.2.1.length ≤ 5)
    (hrc : ∀ rc ∈ x.2.2.2.2.2.2.2.2.2.2.1, rc.2.2.length ≤ 2000)
    (hpq : x.2.2.2.2.2.2.2.2.2.2.2.length ≤ 352000) :
    Sat (aEnc ℓ Pt) (ghostPartsT (ℓ := ℓ) (Pt := Pt)) (ghostJoinPartsShpW 0) x := by
  rcases x with ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pq⟩
  dsimp only at hx7 hcl hce hrl hrc hpq
  subst hx7
  exact sat_ghostJoinPartsShpW_zero isB ver locId remId? rk prevCtr pend cEps sc? rcs pq
    hcl hce hrl hrc hpq

omit [BitCodec Pt] in
/-- Every `some hit` of `bhE2EGuardE` has `hit.1` (`hdr`) from `drv.1.2.2.2` (`sends`) and
`hit.2.1.1` (`bnd.ikB`) from `drv.1.1` (`prins`). -/
private theorem bhE2EGuardE_hit_mem {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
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
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rename_i sbh hsbh
      have hsbh_mem : sbh ∈ (σE.eval ρ).1.2.2.2 :=
        List.mem_of_mem_take (List.mem_of_find?_eq_some hsbh)
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · rename_i uj _
          split at h
          · rename_i hchk
            cases h
            simp only [Bool.and_eq_true, List.any_eq_true] at hchk
            obtain ⟨e, hmem_take, _, heq⟩ := hchk.1.1.1
            have hmem := List.mem_of_mem_take hmem_take
            simp only [eval_e2ePureOp, E2EPureOp.eval, Expr.eval, Env.get, beq_iff_eq] at heq
            exact ⟨⟨sbh, hsbh_mem, rfl⟩, ⟨e, hmem, heq.symm⟩⟩
          · exact absurd h (by simp)

/-- Lifted version: on any hit of `bhE2EGuardE` under `tightShp _ (kindDrvShp ...)`, both
`hdr.ikAPk` and `bnd.ikB` have byte length `≤ 2 ^ 17`. -/
private theorem bhE2EGuardE_hit_ik_lens {S : Setup} {nIO nInst k : ℕ}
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
      have hsbhL : liftVal (Pt := Pt) sbh ∈ (liftVal (Pt := Pt) (σE.eval ρ0)).1.2.2.2 :=
        List.mem_map_of_mem hsbh
      have heL : liftVal (Pt := Pt) e ∈ (liftVal (Pt := Pt) (σE.eval ρ0)).1.1 :=
        List.mem_map_of_mem he
      have h1 : Sat (aEnc ℓ Pt) (PB 32)
          (tightB (.pbytes 32) (500, 2 ^ 17)) (liftVal (Pt := Pt) hit0).1.1 := by
        have hs := (hdrv.1.2.2.2.2 (liftVal (Pt := Pt) sbh) hsbhL).2.2.1
        have hEq : (liftVal (Pt := Pt) hit0).1 = (liftVal (Pt := Pt) sbh).2.2 :=
          congrArg (liftVal (Pt := Pt)) hhdr
        rw [hEq]; exact hs
      have h2 : Sat (aEnc ℓ Pt) (PB 32)
          (tightB (.pbytes 32) (500, 2 ^ 17)) (liftVal (Pt := Pt) hit0).2.1.1 := by
        have hs := (hdrv.1.1.2 (liftVal (Pt := Pt) e) heL).2
        have hEq : (liftVal (Pt := Pt) hit0).2.1.1 = (liftVal (Pt := Pt) e).2 :=
          congrArg (liftVal (Pt := Pt)) hikB
        rw [hEq]; exact hs
      exact ⟨pbLen_le_of_sat_2p17 h1, pbLen_le_of_sat_2p17 h2⟩

end Helpers

/-! ## §2. `extractDrKey32E` and `extractSpkSk32E` (`PureBnd`) -/

section ExtractKeys

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private theorem pb_caseSum_none_left (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {ee : AE Γ (.sum a b)} {er : AE (b :: Γ) (.opt t)} {P : Env Γ → Prop} {Br : ℕ}
    (he : isZeroWork ee = true)
    (hr : PureBnd ℓ w Pt MP er
      (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Sum.inr (envHd ρ')) Br) :
    PureBnd ℓ w Pt MP (.caseSum ee .none er) P Br :=
  (PureBnd.caseSum (PureBnd.zeroWork hWin ee he) (PureBnd.zeroWork hWin .none rfl) hr).mono
    (by omega)

/-- `extractDrKey32E argE` on any zero-work `argE` satisfying `tightShp _ (codecShp (2 ^ 17) _)`. -/
private theorem extractDrKey32E_pb (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))}
    (argE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (harg : isZeroWork (liftE2EExpr (Pt := Pt) argE) = true) :
    PureBnd ℓ w Pt MP
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (extractDrKey32E argE))
      (fun ρ => Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt))
        (tightShp _ (codecShp (2 ^ 17) _)) ((liftE2EExpr (Pt := Pt) argE).eval ρ)) (2 ^ 27) := by
  dsimp only [extractDrKey32E, eCaseSum, v, Ext.wk, liftE2EExpr, lift_pbytesLen32, lift_pbytesToBv256,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine pb_caseSum_none_left hWin harg <| pb_caseSum_none_left hWin rfl <|
    pb_caseSum_none_left hWin rfl <| pb_caseSum_none_left hWin rfl <|
    pb_caseSum_none_left hWin rfl <| pb_caseSum_none_left hWin rfl <|
    pb_caseSum_none_left hWin rfl <| pb_caseSum_none_left hWin rfl ?_
  refine (PureBnd.caseSum (Bl := 2 ^ 27) (PureBnd.zeroWork hWin (.var .zero) rfl) ?_
    (PureBnd.zeroWork hWin .none rfl)).mono (by omega)
  refine (PureBnd.conseq
    (P₁ := fun ρ : Env (_root_.ReductionDsl.drKeyT (ℓ := ℓ) (Pt := Pt) :: _) =>
      (ρ.get .zero).1.length ≤ 2 ^ 17 ∧ (ρ.get .zero).2.1.length ≤ 2 ^ 17 ∧
      (ρ.get .zero).2.2.length ≤ 2 ^ 17)
    (PureBnd.ite
      (PureBnd.and
        (PureBnd.and
          (PureBnd.eqN
            (PureBnd.pbytesLen32 hWin (PureBnd.zeroWork hWin (.fst (.var .zero)) rfl)
              (fun _ h => h.1))
            (PureBnd.nat 32 (fits_of_lt64 hWin (by norm_num))))
          (PureBnd.eqN
            (PureBnd.pbytesLen32 hWin (PureBnd.zeroWork hWin (.fst (.snd (.var .zero))) rfl)
              (fun _ h => h.2.1))
            (PureBnd.nat 32 (fits_of_lt64 hWin (by norm_num)))))
        (PureBnd.eqN
          (PureBnd.pbytesLen32 hWin (PureBnd.zeroWork hWin (.snd (.snd (.var .zero))) rfl)
            (fun _ h => h.2.2))
          (PureBnd.nat 32 (fits_of_lt64 hWin (by norm_num)))))
      (PureBnd.some (PureBnd.pair
        (PureBnd.pair
          (PureBnd.pbytesToBv256 hWin (PureBnd.zeroWork hWin (.fst (.var .zero)) rfl)
            (fun _ h => h.1))
          (PureBnd.pbytesToBv256 hWin (PureBnd.zeroWork hWin (.fst (.snd (.var .zero))) rfl)
            (fun _ h => h.2.1)))
        (PureBnd.pbytesToBv256 hWin (PureBnd.zeroWork hWin (.snd (.snd (.var .zero))) rfl)
          (fun _ h => h.2.2))))
      (PureBnd.zeroWork hWin .none rfl))
    (fun ρ h => by
      have h1 := sat_sum_inr_val h.1.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.1.1.2
      have h2 := sat_sum_inr h1 h.1.1.1.1.1.1.1.2
      have h3 := sat_sum_inr h2 h.1.1.1.1.1.1.2
      have h4 := sat_sum_inr h3 h.1.1.1.1.1.2
      have h5 := sat_sum_inr h4 h.1.1.1.1.2
      have h6 := sat_sum_inr h5 h.1.1.1.2
      have h7 := sat_sum_inr h6 h.1.1.2
      have h8 := sat_sum_inr h7 h.1.2
      have h9 := sat_sum_inl h8 h.2
      cases ρ with | cons dk _ =>
        exact ⟨pbLen_le_of_sat_2p17 h9.1, pbLen_le_of_sat_2p17 h9.2.1, pbLen_le_of_sat_2p17 h9.2.2⟩)
    (by norm_num))

/-- `extractSpkSk32E argE` on any zero-work `argE` satisfying `tightShp _ (codecShp (2 ^ 17) _)`. -/
private theorem extractSpkSk32E_pb (hWin : RAMWordWindow w) {Γ : List (Ty (e2eSig ℓ))}
    (argE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.keyIndRT)
    (harg : isZeroWork (liftE2EExpr (Pt := Pt) argE) = true) :
    PureBnd ℓ w Pt MP
      (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (extractSpkSk32E argE))
      (fun ρ => Sat (aEnc ℓ Pt) (keyIndRT (ℓ := ℓ) (Pt := Pt))
        (tightShp _ (codecShp (2 ^ 17) _)) ((liftE2EExpr (Pt := Pt) argE).eval ρ)) (2 ^ 26) := by
  dsimp only [extractSpkSk32E, eCaseSum, v, Ext.wk, liftE2EExpr, lift_pbytesLen32, lift_pbytesToBv256,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine pb_caseSum_none_left hWin harg <| pb_caseSum_none_left hWin rfl <|
    pb_caseSum_none_left hWin rfl <| pb_caseSum_none_left hWin rfl <|
    pb_caseSum_none_left hWin rfl <| pb_caseSum_none_left hWin rfl <|
    pb_caseSum_none_left hWin rfl <| pb_caseSum_none_left hWin rfl <|
    pb_caseSum_none_left hWin rfl <| pb_caseSum_none_left hWin rfl ?_
  refine (PureBnd.conseq (P₁ := fun ρ : Env (PB (ℓ := ℓ) (Pt := Pt) 32 :: _) =>
      (ρ.get .zero).length ≤ 2 ^ 17)
    (PureBnd.ite
      (PureBnd.eqN
        (PureBnd.pbytesLen32 hWin (PureBnd.zeroWork hWin (.var .zero) rfl) (fun _ h => h))
        (PureBnd.nat 32 (fits_of_lt64 hWin (by norm_num))))
      (PureBnd.some (PureBnd.pbytesToBv256 hWin (PureBnd.zeroWork hWin (.var .zero) rfl) (fun _ h => h)))
      (PureBnd.zeroWork hWin .none rfl))
    (fun ρ h => by
      have h1 := sat_sum_inr_val h.1.1.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.1.1.1.2
      have h2 := sat_sum_inr h1 h.1.1.1.1.1.1.1.1.2
      have h3 := sat_sum_inr h2 h.1.1.1.1.1.1.1.2
      have h4 := sat_sum_inr h3 h.1.1.1.1.1.1.2
      have h5 := sat_sum_inr h4 h.1.1.1.1.1.2
      have h6 := sat_sum_inr h5 h.1.1.1.1.2
      have h7 := sat_sum_inr h6 h.1.1.1.2
      have h8 := sat_sum_inr h7 h.1.1.2
      have h9 := sat_sum_inr h8 h.1.2
      have h10 := sat_sum_inr h9 h.2
      cases ρ with | cons sk _ => exact pbLen_le_of_sat_2p17 h10)
    (by norm_num))

end ExtractKeys

/-! ## §3. `initFixedSpkBobE`, `initFixedSpkAliceE`, & `initFixedSpkGsE` (`KEOK`) -/

section InitFixedSpk

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)

local notation "QC" => compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
local notation "QDOM" => (fun _ _ => True)

private theorem initFixedSpkBobE_keok (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))}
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
    lift_sessionKeyPairGen, lift_spqrV1InitOp,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine keok_mono (B := 0 + (0 + 600000 + (0 + 20027648 + 1705000000)))
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, hkeys])) ?_)
    (by norm_num)
  refine KEOK.letE
    (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
      (Q := fun _ _ => True) (Bq := 600000) hℓ (by norm_num) _ rfl rfl rfl _
      (KEOK.zeroWork_eq (B := 0) _ rfl)
      (fun _ x _ _ => ⟨xq17_liftE2E_sessionKeyPairGen_of_le S ℓ w Pt MP hWin le_rfl x, trivial⟩)
      (fun _ _ _ _ _ _ => True.intro)) ?_
  refine KEOK.letE
    (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
      (Q := fun _ (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote) => bs.length ≤ 352000)
      (Bq := 20027648) hℓ (by norm_num)
      (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl rfl rfl _
      (KEOK.zeroWork_eq (B := 0) _ rfl)
      (fun _ x _ _ => ⟨xq17_spqrV1InitOp_uncond_of_le S ℓ w Pt MP hWin le_rfl x, trivial⟩)
      (fun _ _ y _ _ hsy => pq_len_le_352000_of_sat_cap y hsy)) ?_
  refine keok_triv (B := 5000000 + 1700000000)
    (KEOK.ghostStateJoin (cap := 2 ^ 17) (epMax := 0) hWin (by norm_num) (a := _)
      (by simp [ExprOps, IsPureE2EOp]) ?_)
    (by norm_num)
  refine PureBnd.toKEOK_post (B := 5000000) ?_ ?_
  · refine ((PureBnd.pair (PureBnd.zeroWork hWin (.bool true) rfl)
      (PureBnd.pair (PureBnd.u32Lit hWin _)
      (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
      (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
      (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
      (PureBnd.pair (PureBnd.u32Lit hWin 0#32)
      (PureBnd.pair (PureBnd.zeroWork hWin (.bool false) rfl)
      (PureBnd.pair (PureBnd.zeroWork hWin (.nat 0) rfl)
      (PureBnd.pair (PureBnd.zeroWork hWin .nil rfl)
      (PureBnd.pair (PureBnd.some (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.pair (PureBnd.zeroWork hWin _ rfl) (PureBnd.u32Lit hWin 0#32))))
      (PureBnd.pair (PureBnd.zeroWork hWin .nil rfl)
        (PureBnd.zeroWork hWin (.var .zero) rfl)))))))))))).mono (B₂ := 5000000)
      (by norm_num)).conseq (fun _ _ => trivial) le_rfl
  · intro ρ hP
    cases ρ with | cons x ρ₀ =>
    simp only [Expr.eval, Env.get, envHd, envTl] at hP ⊢
    exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) hP.2

private theorem initFixedSpkAliceE_keok (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))}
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
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine keok_mono
    (B := 0 + ((0 + 600000 + (0 + 600000 + (0 + 20027648))) + (0 + 839296 + 1705000000)))
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, hkeys])) ?_)
    (by norm_num)
  refine KEOK.letE
    (KEOK.pair
      (KEOK.fst (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
        (Q := fun _ _ => True) (Bq := 600000) hℓ (by norm_num) _ rfl rfl rfl _
        (KEOK.zeroWork_eq (B := 0) _ rfl)
        (fun _ x _ _ => ⟨xq17_liftE2E_sessionKeyPairGen_of_le S ℓ w Pt MP hWin le_rfl x, trivial⟩)
        (fun _ _ _ _ _ _ => True.intro)))
      (KEOK.pair
        (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
          (Q := fun _ _ => True) (Bq := 600000) hℓ (by norm_num) _ rfl rfl rfl _
          (KEOK.zeroWork_eq (B := 0) _ rfl)
          (fun _ x _ _ => ⟨xq17_liftE2E_sessionKeyPairGen_of_le S ℓ w Pt MP hWin le_rfl x, trivial⟩)
          (fun _ _ _ _ _ _ => True.intro))
        (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
          (Q := fun _ (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote) => bs.length ≤ 352000)
          (Bq := 20027648) hℓ (by norm_num)
          (.inr (.inr (.inr (.inl .spqrV1InitOp)))) rfl rfl rfl _
          (KEOK.zeroWork_eq (B := 0) _ rfl)
          (fun _ x _ _ => ⟨xq17_spqrV1InitOp_uncond_of_le S ℓ w Pt MP hWin le_rfl x, trivial⟩)
          (fun _ _ y _ _ hsy => pq_len_le_352000_of_sat_cap y hsy)))) ?_
  refine KEOK.caseOpt (Bbody := 1705000000)
    (KEOK.tabledSimple (cap := 2 ^ 17) (hWin := hWin) (qc := QC) (Q_dom := QDOM)
      (Q := fun _ _ => True) (Bq := 839296)
      hℓ (by norm_num) _ rfl rfl rfl _
      (KEOK.zeroWork_eq (B := 0) _ rfl)
      (fun _ x _ _ => ⟨xq17_sessRcc_uncond_of_le S ℓ w Pt MP hWin le_rfl x, trivial⟩)
      (fun _ _ _ _ _ _ => True.intro)) ?_ ?_
  · refine keok_triv (B := 5000000 + 1700000000)
      (KEOK.ghostStateJoin (cap := 2 ^ 17) (epMax := 0) hWin (by norm_num) (a := _)
        (by simp [ExprOps, IsPureE2EOp]) ?_)
      (by norm_num)
    refine PureBnd.toKEOK_post (B := 5000000) ?_ ?_
    · refine ((PureBnd.pair (PureBnd.zeroWork hWin (.bool false) rfl)
        (PureBnd.pair (PureBnd.u32Lit hWin _)
        (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.pair (PureBnd.u32Lit hWin 0#32)
        (PureBnd.pair (PureBnd.zeroWork hWin (.bool true) rfl)
        (PureBnd.pair (PureBnd.zeroWork hWin (.nat 0) rfl)
        (PureBnd.pair (PureBnd.cons (PureBnd.zeroWork hWin (.nat 0) rfl)
          (PureBnd.zeroWork hWin .nil rfl) (fun _ _ => fits_of_lt64 hWin (by simp [Expr.eval])))
        (PureBnd.pair (PureBnd.zeroWork hWin .none rfl)
        (PureBnd.pair (PureBnd.cons
          (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
            (PureBnd.pair (PureBnd.some (PureBnd.pair (PureBnd.zeroWork hWin _ rfl) (PureBnd.u32Lit hWin 0#32)))
              (PureBnd.zeroWork hWin .nil rfl)))
          (PureBnd.zeroWork hWin .nil rfl) (fun _ _ => fits_of_lt64 hWin (by simp [Expr.eval])))
        (PureBnd.zeroWork hWin _ rfl)))))))))))).mono (B₂ := 5000000)
        (by norm_num)).conseq (fun _ _ => trivial) le_rfl
    · intro ρ hP
      cases ρ with | cons x ρ₀ =>
      simp only [Expr.eval, Env.get, envHd, envTl] at hP ⊢
      exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) hP.1.2.2.2
  · refine keok_triv (B := 5000000 + 1700000000)
      (KEOK.ghostStateJoin (cap := 2 ^ 17) (epMax := 0) hWin (by norm_num) (a := _)
        (by simp [ExprOps, IsPureE2EOp]) ?_)
      (by norm_num)
    refine PureBnd.toKEOK_post (B := 5000000) ?_ ?_
    · refine ((PureBnd.pair (PureBnd.zeroWork hWin (.bool false) rfl)
        (PureBnd.pair (PureBnd.u32Lit hWin _)
        (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
        (PureBnd.pair (PureBnd.u32Lit hWin 0#32)
        (PureBnd.pair (PureBnd.zeroWork hWin (.bool true) rfl)
        (PureBnd.pair (PureBnd.zeroWork hWin (.nat 0) rfl)
        (PureBnd.pair (PureBnd.cons (PureBnd.zeroWork hWin (.nat 0) rfl)
          (PureBnd.zeroWork hWin .nil rfl) (fun _ _ => fits_of_lt64 hWin (by simp [Expr.eval])))
        (PureBnd.pair (PureBnd.some (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
          (PureBnd.pair (PureBnd.zeroWork hWin _ rfl) (PureBnd.u32Lit hWin 0#32))))
        (PureBnd.pair (PureBnd.cons
          (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
            (PureBnd.pair (PureBnd.some (PureBnd.pair (PureBnd.zeroWork hWin _ rfl) (PureBnd.u32Lit hWin 0#32)))
              (PureBnd.zeroWork hWin .nil rfl)))
          (PureBnd.zeroWork hWin .nil rfl) (fun _ _ => fits_of_lt64 hWin (by simp [Expr.eval])))
        (PureBnd.zeroWork hWin _ rfl)))))))))))).mono (B₂ := 5000000)
        (by norm_num)).conseq (fun _ _ => trivial) le_rfl
    · intro ρ hP
      rcases ρ with _ | ⟨_, _ | ⟨x, ρ₀⟩⟩
      simp only [Expr.eval, Env.get, envHd, envTl] at hP ⊢
      exact sat_ghostJoinPartsShpW_zero_of_proj _ rfl (by simp) (by simp) (by simp) (by simp) hP.1.2.2.2

private theorem initFixedSpkGsE_keok (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))}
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
    (KEOK.letE (Qb := fun _ _ => True)
      (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hids, harg]))
      (keok_triv (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True)
        (keok_triv (KEOK.pair (Qa := fun _ _ => True) (Qb := fun _ _ => True) ?_ ?_) le_rfl)
        (KEOK.zeroWork (Q := fun _ _ => True) (B := 0) _ rfl (fun _ _ => trivial))) le_rfl))
    (by norm_num)
  · apply initFixedSpkAliceE_keok (S := S) (MP := MP) (Γ := _ :: Γ) hWin hℓ <;> rfl
  · apply initFixedSpkBobE_keok (S := S) (MP := MP) (Γ := _ :: Γ) hWin hℓ <;> rfl

end InitFixedSpk

/-! ## §4. `StartAndExtSmAux.bhE2EGuardE` (`aExpr` + `KEOK.pure_aExpr_cost`) -/

section GuardSection

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

/-- Closed 1-slot inner body of `StartAndExtSmAux.bhE2EGuardE`. -/
private def fsGuardInnerRaw (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget) (qStart : ℕ) :
    Expr (e2eOps ℓ P C K decT encT)
      [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]
      (.opt (.prod hdrT (.prod bundleT
        (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv))))) :=
  let nI := min qStart (min b.q_total S.N_send_tot)
  let nSend := min b.q_total S.N_send_tot
  let nSpk := min b.q_total S.N_spk_tot
  let nOpk := min b.q_total S.N_opk_tot
  let ps : Var [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)] _ := .zero
  .ite (eAny nI (drvInsts (.fst (v ps))) fun d =>
          e2eSidEqE (miSid (v d)) (.snd (v ps)))
    .none
    (eCaseOpt
      (eFind nSend (mbSends (drvBase (.fst (v ps)))) fun sbh =>
        e2eSidEqE (.fst (v sbh)) (.snd (v ps)))
      .none
      (fun sbh =>
        .ite (eAny nI (drvInsts (.fst (v ps))) fun d =>
                e2ePureOp (.pbytesEq 32 32)
                  (.pair (hdrEkA (miHdr (v d))) (hdrEkA (.snd (.snd (v sbh))))))
          .none
          (eCaseOpt
            (guardFindBundleE nSpk (mbBundles (drvBase (.fst (v ps))))
              (.fst (.snd (v sbh))) (.snd (.snd (v sbh))))
            .none
            (fun uj =>
              .ite (.and (.and (guardCheckPrinOpkE b.q_total nOpk (drvBase (.fst (v ps)))
                      (v uj) (.fst (.snd (v sbh))))
                    (guardOpkAvailableE nI b.q_total (drvInstMeta (.fst (v ps)))
                      (drvConsumedOpks (.fst (v ps))) (v uj) (.fst (.snd (v sbh)))))
                    (guardCorrOkE b.q_total (drvCorrPrins (.fst (v ps))) (.fst (v uj))
                      (.fst (.snd (v sbh)))))
                (.some (.pair (.snd (.snd (v sbh))) (.pair (.fst (.snd (v sbh))) (v uj))))
                .none))))

private def fsGuardInner (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :=
  liftE2EExpr (Pt := Pt) (fsGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT
    MP.sp.encT b qStart)

private theorem fsGuardInnerRaw_ops (b : QueryBudget) (qStart : ℕ)
    (Q : AtomicPureOp → Prop) (R : ℕ → Prop)
    (hR : R S.N_id ∧ R S.N_recv ∧ R S.N_opk ∧ R S.N_no_opk ∧ R S.N_send_opk ∧ R S.N_send_no_opk)
    (hfe : ∀ n, R n → Q (.finEq n)) (hfv : ∀ n, R n → Q (.finVal n))
    (hpb : Q (.pbytesEq 32 32)) (hpb' : Q (.pbytesEq 1568 1568))
    (hpe : Q .pu32Eq) (hpo : Q .pu32OfNat) (hpt : Q .pu32ToNat) :
    ExprOps (fun o => Sum.elim (fun p => Q (liftPureOp p)) (fun _ => False) o)
      (fsGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  simp [fsGuardInnerRaw, guardFindBundleE, guardCheckPrinOpkE, guardOpkAvailableE, guardCorrOkE,
    bhBaseOpkOkE, e2eSidEqE, drvInsts, drvInstMeta, drvConsumedOpks, drvBase, drvCorrPrins,
    mbSends, mbBundles, mbPrins, mbOpks, miSid, miHdr, imRespPrin, imRespSpkIdx, imOpkId,
    bndSpkB, bndPqB, bndIkB, bndOpkB, hdrEkA, hdrSpkId, hdrPqId, optMapE, eLet, eCaseOpt, eCaseSum,
    eFind, eAny, v, e2ePureOp, liftPureOp, ExprOps, hfe, hfv, hpb, hpb', hpe, hpo, hpt,
    h1, h2, h3, h4, h5, h6]

private theorem fsGuardInner_pure (b : QueryBudget) (qStart : ℕ) :
    ExprOps IsPureE2EOp (fsGuardInner S ℓ Pt MP b qStart) := by
  refine exprOps_mono ?_ _ (exprOps_liftE2EExpr_pure (fun _ => True) _
    (fsGuardInnerRaw_ops (MP := MP) b qStart (fun _ => True) (fun _ => True)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (fun _ _ => trivial) (fun _ _ => trivial)
      trivial trivial trivial trivial trivial))
  intro o ho
  rcases o with (o | o) | o
  · trivial
  · exact ho.elim
  · exact ho.elim

private theorem bits_div_256_zero {n : ℕ} (h : n ≤ 2 ^ 32) : bits n / 256 = 0 := by
  have h1 : bits n ≤ bits (2 ^ 32) := bits_mono h
  have h2 : bits (2 ^ 32) = 33 := by simp only [bits, Nat.log_pow (by norm_num : 1 < 2)]
  omega

private theorem fsGuardInner_cw (b : QueryBudget) (qStart : ℕ) (hS : SetupFits32 S)
    (hp : ExprOps IsPureE2EOp (fsGuardInner S ℓ Pt MP b qStart)) :
    ExprOps (fun o => compPureCw ℓ Pt 16000 0 3839 0 o ≤ 27200 * (atomicPureOps ℓ Pt).cost o)
      (pureifyExpr (fsGuardInner S ℓ Pt MP b qStart) hp) := by
  let Q : AtomicPureOp → Prop :=
    fun o => compPureCw ℓ Pt 16000 0 3839 0 o ≤ 27200 * (atomicPureOps ℓ Pt).cost o
  refine exprOps_pureifyExpr_of Q _ hp (exprOps_liftE2EExpr_pure Q _
    (fsGuardInnerRaw_ops (MP := MP) b qStart Q (fun n => n ≤ 2 ^ 32) hS ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · intro n hn; have hb := bits_div_256_zero hn
    simp only [Q, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
      sessLeafCap, AtomicPureOp.cost, hb]; omega
  · intro n hn; have hb := bits_div_256_zero hn
    simp only [Q, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
      sessLeafCap, AtomicPureOp.cost, hb]; omega
  · simp only [Q, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
      sessLeafCap, AtomicPureOp.cost, PNat.val_ofNat]; omega
  · simp only [Q, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
      sessLeafCap, AtomicPureOp.cost, PNat.val_ofNat]; omega
  · simp only [Q, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
      sessLeafCap, AtomicPureOp.cost]; omega
  · simp only [Q, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
      sessLeafCap, AtomicPureOp.cost]; omega
  · simp only [Q, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
      sessLeafCap, AtomicPureOp.cost]; omega

attribute [local irreducible] compPureGateHooks

private abbrev fsΓ1 (S : Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]

private abbrev fsΓs (S : Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  Computational.Proofs.E2E.Dsl.M3Interfaces.e2eMirrorSendEntryTy S ℓ :: fsΓ1 S ℓ

private abbrev fsΓu (S : Setup) (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  .prod (CryptoVerification.E2E.Costed.FinT S.N_id) (CryptoVerification.E2E.Costed.FinT S.N_recv) ::
    fsΓs S ℓ

private theorem fsSeg_sidInst [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (nIO nInst k : ℕ) (hS : SetupFits32 S) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (liftE2EExpr (Pt := Pt) (e2eSidEqE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Γ := e2eModelInstTy S ℓ :: fsΓ1 S ℓ) (miSid (.var .zero)) (.snd (.var (.succ .zero))))))
    (q : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (exprUnInl _ p)) :
    (aExpr w (psH ℓ Pt w 0 0)
      (.cons (psShp S ℓ Pt nIO nInst k).1.2.2.2.1.2 (.cons (psShp S ℓ Pt nIO nInst k) .nil))
      (exprUnInl _ q)).2 := by
  dsimp only [e2eSidEqE, miSid, eLet, eCaseSum, v, Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr, lift_finEq]
  dsimp only [exprUnInl, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  and_intros
  all_goals first
    | (guard_target =ₛ True; exact True.intro)
    | (guard_target = Caps w _ ((psH ℓ Pt w 0 0).opShp (AtomicPureOp.finEq _) _)
       refine (finEq_ok hFio _ ?_).1; exact Nat.le_of_ble_eq_true rfl)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
        ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.finEq _) _ + 1))
       refine (finEq_ok hFio _ ?_).2; exact Nat.le_of_ble_eq_true rfl)

private theorem fsSeg_sidSend [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (nIO nInst k : ℕ) (hS : SetupFits32 S) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (liftE2EExpr (Pt := Pt) (e2eSidEqE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Γ := fsΓs S ℓ) (.fst (.var .zero)) (.snd (.var (.succ .zero))))))
    (q : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (exprUnInl _ p)) :
    (aExpr w (psH ℓ Pt w 0 0)
      (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2 (.cons (psShp S ℓ Pt nIO nInst k) .nil))
      (exprUnInl _ q)).2 := by
  dsimp only [e2eSidEqE, eLet, eCaseSum, v, Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr, lift_finEq]
  dsimp only [exprUnInl, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  and_intros
  all_goals first
    | (guard_target =ₛ True; exact True.intro)
    | (guard_target = Caps w _ ((psH ℓ Pt w 0 0).opShp (AtomicPureOp.finEq _) _)
       refine (finEq_ok hFio _ ?_).1; exact Nat.le_of_ble_eq_true rfl)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
        ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.finEq _) _ + 1))
       refine (finEq_ok hFio _ ?_).2; exact Nat.le_of_ble_eq_true rfl)

private theorem fsSeg_findBundle [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (b : QueryBudget) (nIO nInst k : ℕ)
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (liftE2EExpr (Pt := Pt) (guardFindBundleE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := fsΓs S ℓ)
        (min b.q_total S.N_spk_tot) (mbBundles (drvBase (.fst (.var (.succ .zero)))))
        (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))))
    (q : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (exprUnInl _ p)) :
    (aExpr w (psH ℓ Pt w 0 0)
      (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2 (.cons (psShp S ℓ Pt nIO nInst k) .nil))
      (exprUnInl _ q)).2 := by
  dsimp only [guardFindBundleE, mbBundles, drvBase, bndSpkB, bndPqB, hdrSpkId, hdrPqId, optMapE,
    eLet, eCaseOpt, eFind, v, Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr, lift_finVal, lift_pbytesEq, lift_pu32Eq, lift_pu32OfNat]
  dsimp only [exprUnInl, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  simp only [psS_bSpk, psS_bPq, psS_sSpk, psS_sPq]
  and_intros
  all_goals try exact True.intro
  all_goals try (guard_target = Fits w (min _ _); exact lt_of_le_of_lt (by omega) hqF)
  all_goals try (guard_target = Caps w (AtomicPureOp.cod _ _ AtomicPureOp.pu32OfNat) _; refine (pu32OfNat_ok hw64 hFio _ ?_).1; rw [finVal_shp]; exact bits_le32 (by omega))
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo AtomicPureOp.pu32OfNat _ + 1)); refine (pu32OfNat_ok hw64 hFio _ ?_).2; rw [finVal_shp]; exact bits_le32 (by omega))
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo AtomicPureOp.pu32Eq _ + 1)); exact (pu32Eq_ok hFio _).2)
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.pbytesEq _ _) _ + 1)); refine (pbytesEq_ok hFio _ ?_ ?_ ?_).2 <;> (simp only [PNat.val_ofNat]; omega))
  all_goals try (guard_target = Caps w (AtomicPureOp.cod _ _ (AtomicPureOp.finVal _)) _; refine (finVal_ok hw64 hFio ?_ _ ?_).1 <;> first | omega | exact Nat.le_of_ble_eq_true rfl)
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.finVal _) _ + 1)); refine (finVal_ok hw64 hFio ?_ _ ?_).2 <;> first | omega | exact Nat.le_of_ble_eq_true rfl)

private theorem fsSeg_checkPrinOpk [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (b : QueryBudget) (nIO nInst k : ℕ)
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (liftE2EExpr (Pt := Pt) (guardCheckPrinOpkE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := fsΓu S ℓ)
        b.q_total (min b.q_total S.N_opk_tot) (drvBase (.fst (.var (.succ (.succ .zero)))))
        (.var .zero) (.fst (.snd (.var (.succ .zero)))))))
    (q : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (exprUnInl _ p))
    (uShp : Shp (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (hU : fitB _ uShp ≤ 2 ^ 12) :
    (aExpr w (psH ℓ Pt w 0 0)
      (.cons uShp (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2 (.cons (psShp S ℓ Pt nIO nInst k) .nil)))
      (exprUnInl _ q)).2 := by
  dsimp only [guardCheckPrinOpkE, bhBaseOpkOkE, drvBase, mbPrins, mbOpks, bndIkB, bndOpkB,
    eLet, eCaseOpt, eAny, v, Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr, lift_finEq, lift_finVal, lift_pbytesEq, lift_pu32Eq, lift_pu32OfNat,
    lift_pu32ToNat]
  dsimp only [exprUnInl, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  simp only [psP_bik, psP_bopk, psP_c1, psP_c2, psP_c3, psP_c4, psP_d1, psP_d2, psP_d3]
  and_intros
  all_goals try exact True.intro
  all_goals try (guard_target =ₛ Fits w b.q_total; exact hqF)
  all_goals try (guard_target = Fits w (min _ _); exact lt_of_le_of_lt (by omega) hqF)
  all_goals try (guard_target = Caps w (AtomicPureOp.cod _ _ (AtomicPureOp.finVal _)) _; refine (finVal_ok hw64 hFio ?_ _ ?_).1 <;> (dsimp only [fitB, AtomicPureOp.dom, atomicPureOps, liftTy, CryptoVerification.E2E.Costed.FinT] at *; omega))
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.finVal _) _ + 1)); refine (finVal_ok hw64 hFio ?_ _ ?_).2 <;> (dsimp only [fitB, AtomicPureOp.dom, atomicPureOps, liftTy, CryptoVerification.E2E.Costed.FinT] at *; omega))
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.finEq _) _ + 1)); refine (finEq_ok hFio _ ?_).2; dsimp only [fitB, AtomicPureOp.dom, atomicPureOps, liftTy, CryptoVerification.E2E.Costed.FinT] at hU ⊢; omega)
  all_goals try (guard_target = Caps w (AtomicPureOp.cod _ _ AtomicPureOp.pu32OfNat) _; refine (pu32OfNat_ok hw64 hFio _ ?_).1; rw [finVal_shp]; exact bits_le32 (by omega))
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo AtomicPureOp.pu32OfNat _ + 1)); refine (pu32OfNat_ok hw64 hFio _ ?_).2; rw [finVal_shp]; exact bits_le32 (by omega))
  all_goals try (guard_target = Caps w (AtomicPureOp.cod _ _ AtomicPureOp.pu32ToNat) _; refine (pu32ToNat_ok hw64 hFio _ ?_).1; dsimp only [fitB, AtomicPureOp.dom, atomicPureOps]; omega)
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo AtomicPureOp.pu32ToNat _ + 1)); refine (pu32ToNat_ok hw64 hFio _ ?_).2; dsimp only [fitB, AtomicPureOp.dom, atomicPureOps]; omega)
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo AtomicPureOp.pu32Eq _ + 1)); exact (pu32Eq_ok hFio _).2)
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.pbytesEq _ _) _ + 1)); refine (pbytesEq_ok hFio _ ?_ ?_ ?_).2 <;> (simp only [PNat.val_ofNat]; omega))

private theorem fsSeg_opkAvailable [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart nIO nInst k : ℕ)
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (liftE2EExpr (Pt := Pt) (guardOpkAvailableE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := fsΓu S ℓ)
        (min qStart (min b.q_total S.N_send_tot)) b.q_total
        (drvInstMeta (.fst (.var (.succ (.succ .zero)))))
        (drvConsumedOpks (.fst (.var (.succ (.succ .zero)))))
        (.var .zero) (.fst (.snd (.var (.succ .zero)))))))
    (q : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (exprUnInl _ p))
    (uShp : Shp (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (hU : fitB _ uShp ≤ 2 ^ 12) :
    (aExpr w (psH ℓ Pt w 0 0)
      (.cons uShp (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2 (.cons (psShp S ℓ Pt nIO nInst k) .nil)))
      (exprUnInl _ q)).2 := by
  dsimp only [guardOpkAvailableE, drvInstMeta, drvConsumedOpks, imRespPrin, imRespSpkIdx, imOpkId,
    bndOpkB, eLet, eCaseOpt, eAny, v, Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr, lift_finEq, lift_finVal, lift_pu32Eq, lift_pu32ToNat]
  dsimp only [exprUnInl, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  and_intros
  all_goals try exact True.intro
  all_goals try (guard_target =ₛ Fits w b.q_total; exact hqF)
  all_goals try (guard_target = Fits w (min _ _); exact lt_of_le_of_lt (by omega) hqF)
  all_goals try (guard_target = Caps w (AtomicPureOp.cod _ _ (AtomicPureOp.finVal _)) _; refine (finVal_ok hw64 hFio ?_ _ ?_).1 <;> (dsimp only [psShp, kindDrvShp, codecShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, tightShp, tightB, Shp.max, Shp.zero, fitB, AtomicPureOp.dom, atomicPureOps, liftTy, CryptoVerification.E2E.Costed.FinT] at hU ⊢; omega))
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.finVal _) _ + 1)); refine (finVal_ok hw64 hFio ?_ _ ?_).2 <;> (dsimp only [psShp, kindDrvShp, codecShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, tightShp, tightB, Shp.max, Shp.zero, fitB, AtomicPureOp.dom, atomicPureOps, liftTy, CryptoVerification.E2E.Costed.FinT] at hU ⊢; omega))
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo (AtomicPureOp.finEq _) _ + 1)); refine (finEq_ok hFio _ ?_).2; dsimp only [psShp, kindDrvShp, codecShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, tightShp, tightB, Shp.max, Shp.zero, fitB, AtomicPureOp.dom, atomicPureOps, liftTy, CryptoVerification.E2E.Costed.FinT] at hU ⊢; omega)
  all_goals try (guard_target = Caps w (AtomicPureOp.cod _ _ AtomicPureOp.pu32ToNat) _; refine (pu32ToNat_ok hw64 hFio _ ?_).1; dsimp only [psShp, kindDrvShp, codecShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, tightShp, tightB, Shp.max, Shp.zero, fitB, AtomicPureOp.dom, atomicPureOps]; omega)
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo AtomicPureOp.pu32ToNat _ + 1)); refine (pu32ToNat_ok hw64 hFio _ ?_).2; dsimp only [psShp, kindDrvShp, codecShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, tightShp, tightB, Shp.max, Shp.zero, fitB, AtomicPureOp.dom, atomicPureOps]; omega)
  all_goals try (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w 0 0).opIo AtomicPureOp.pu32Eq _ + 1)); exact (pu32Eq_ok hFio _).2)

private theorem fsSeg_corrOk [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (b : QueryBudget) (nIO nInst k : ℕ)
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (liftE2EExpr (Pt := Pt) (guardCorrOkE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := fsΓu S ℓ)
        b.q_total (drvCorrPrins (.fst (.var (.succ (.succ .zero)))))
        (.fst (.var .zero)) (.fst (.snd (.var (.succ .zero)))))))
    (q : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (exprUnInl _ p))
    (uShp : Shp (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (hU : fitB _ uShp ≤ 2 ^ 12) :
    (aExpr w (psH ℓ Pt w 0 0)
      (.cons uShp (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2 (.cons (psShp S ℓ Pt nIO nInst k) .nil)))
      (exprUnInl _ q)).2 := by
  dsimp only [guardCorrOkE, drvCorrPrins, bndOpkB, eLet, eCaseOpt, eAny, v, Ext.wk, Ext.refl,
    Ext.step]
  dsimp only [liftE2EExpr, lift_finEq]
  dsimp only [exprUnInl, aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  and_intros
  all_goals try (guard_target =ₛ True; exact True.intro)
  all_goals try (guard_target =ₛ Fits w b.q_total; exact hqF)
  all_goals try refine (finEq_ok hFio _ ?_).1
  all_goals try refine (finEq_ok hFio _ ?_).2
  all_goals (dsimp only [psShp, kindDrvShp, codecShp,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap,
    tightShp, tightB, Shp.max, Shp.zero, fitB,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT] at hU ⊢; omega)

private theorem fsU_fit [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (b : QueryBudget) (nIO nInst k : ℕ)
    (p0 : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (liftE2EExpr (Pt := Pt) (guardFindBundleE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := fsΓs S ℓ)
        (min b.q_total S.N_spk_tot) (mbBundles (drvBase (.fst (.var (.succ .zero)))))
        (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))))
    (q0 : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp
      (exprUnInl _ p0)) :
    fitB _ (aExpr w (psH ℓ Pt w 0 0)
      (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2 (.cons (psShp S ℓ Pt nIO nInst k) .nil))
      (exprUnInl _ q0)).1 ≤ 2 ^ 12 := by
  dsimp only [guardFindBundleE, mbBundles, drvBase, optMapE, eLet, eCaseOpt, eFind, v,
    Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr]
  dsimp only [exprUnInl]
  dsimp only [aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  dsimp only [psShp, tightShp, tightB, kindDrvShp,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, codecShp,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap,
    Shp.max, Shp.zero, fitB]
  omega

private theorem fsGuardInner_aExpr_ok [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart nIO nInst k : ℕ)
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hp : ExprOps IsPureE2EOp (fsGuardInner S ℓ Pt MP b qStart)) :
    (aExpr w (psH ℓ Pt w 0 0)
      (.cons (psShp S ℓ Pt nIO nInst k) .nil)
      (pureifyExpr (fsGuardInner S ℓ Pt MP b qStart) hp)).2 := by
  dsimp only [fsGuardInner, fsGuardInnerRaw, drvInsts, drvBase, mbSends, miHdr, hdrEkA, eCaseOpt,
    eFind, eAny, v, Ext.wk, Ext.refl, Ext.step]
  dsimp only [liftE2EExpr, lift_pbytesEq]
  dsimp only [pureifyExpr, exprUnInl]
  dsimp only [aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  repeat' (with_reducible apply And.intro)
  all_goals try (guard_target =ₛ True; exact True.intro)
  all_goals try (guard_target = Fits w (min _ _); exact lt_of_le_of_lt (by omega) hqF)
  · exact fsSeg_sidInst (MP := MP) nIO nInst k hS hFio _ _
  · exact fsSeg_sidSend (MP := MP) nIO nInst k hS hFio _ _
  · exact (psSeg_hdrEk hFio).1
  · exact (psSeg_hdrEk hFio).2
  · exact fsSeg_findBundle (MP := MP) hWin b nIO nInst k hS hqF hFio _ _
  · exact fsSeg_checkPrinOpk (MP := MP) hWin b nIO nInst k hS hqF hFio _ _ _
      (fsU_fit (MP := MP) b nIO nInst k _ _)
  · exact fsSeg_opkAvailable (MP := MP) hWin b qStart nIO nInst k hS hqF hFio _ _ _
      (fsU_fit (MP := MP) b nIO nInst k _ _)
  · exact fsSeg_corrOk (MP := MP) b nIO nInst k hS hqF hFio _ _ _
      (fsU_fit (MP := MP) b nIO nInst k _ _)

private theorem fsGuardInner_keok [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
    (hWin : RAMWordWindow w) {b : QueryBudget} {qStart nIO nInst k : ℕ}
    (hS : SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    KEOK S ℓ w (2 ^ 17) MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (Γ := liftCtx (Pt := Pt) [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (fun ρ₁ => Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
        (tightShp _ (kindDrvShp S ℓ nIO nInst k)) (envHd ρ₁).1)
      (fsGuardInner S ℓ Pt MP b qStart)
      (fun ρ₁ y => y = (fsGuardInner S ℓ Pt MP b qStart).eval ρ₁)
      (27200 * (fsGuardInner S ℓ Pt MP b qStart).cost) :=
  KEOK.pure_aExpr_cost hWin 16000 0 3839 0 27200 (sessPureHooks ℓ Pt)
    (sessPureHooks_sound ℓ Pt hPt)
    (.cons (psShp S ℓ Pt nIO nInst k) .nil)
    (fsGuardInner S ℓ Pt MP b qStart) (fsGuardInner_pure (MP := MP) b qStart)
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨x, ρ⟩
      exact ⟨⟨hp, sat_tightShp _ _ x.2 (sat_sid hS 0 x.2)⟩, by cases ρ; trivial⟩)
    (fsGuardInner_aExpr_ok (MP := MP) hWin b qStart nIO nInst k hS hqF hFio _)
    (fsGuardInner_cw (MP := MP) b qStart hS _) le_rfl (fun _ _ _ _ => rfl)

private theorem bhE2EGuardE_raw_eq_let_ren {Γ : List (Ty (e2eSig ℓ))} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)) :
    bhE2EGuardE (min qStart (min b.q_total S.N_send_tot)) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
      σE sidE =
    .letE (.pair σE sidE)
      ((fsGuardInnerRaw (S := S) (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b qStart).renameM
        (fun {_} v => match v with | .zero => .zero)) := by
  rfl

private theorem bhE2EGuardE_eq_let_ren {Γ : List (Ty (e2eSig ℓ))} (b : QueryBudget) (qStart : ℕ)
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (CryptoVerification.E2E.Costed.sidT S)) :
    liftE2EExpr (Pt := Pt) (bhE2EGuardE (min qStart (min b.q_total S.N_send_tot)) b.q_total
      (min b.q_total S.N_spk_tot) (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
      σE sidE) =
    .letE (.pair (liftE2EExpr (Pt := Pt) σE) (liftE2EExpr (Pt := Pt) sidE))
      ((fsGuardInner S ℓ Pt MP b qStart).renameM (fun {_} v => match v with | .zero => .zero)) := by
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
    rw [bhE2EGuardE_raw_eq_let_ren (MP := MP)]
    simp only [Expr.cost, _root_.ReductionDsl.Expr.renameM_cost]
    omega
  rw [hbody] at h1
  unfold finishStartSpkHaltedClampedCostAct
  omega

attribute [local irreducible] fsGuardInner

private theorem bhE2EGuardE_keok [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
    (hWin : RAMWordWindow w) {b : QueryBudget} {qStart nIO nInst k : ℕ}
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
    KEOK S ℓ w (2 ^ 17) MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      P
      (liftE2EExpr (Pt := Pt) (bhE2EGuardE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
        (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot) σE sidE))
      (fun _ y => ∀ hit, y = some hit → hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17)
      (27200 * (fsGuardInner S ℓ Pt MP b qStart).cost) := by
  rw [bhE2EGuardE_eq_let_ren]
  refine keok_mono (B := 0 + 27200 * (fsGuardInner S ℓ Pt MP b qStart).cost)
    (KEOK.letE
      (Qb := fun _ (y : (liftTy (Pt := Pt) (.opt (.prod hdrT (.prod bundleT
        (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))))).denote) =>
        ∀ hit, y = some hit → hit.1.1.length ≤ 2 ^ 17 ∧ hit.2.1.1.length ≤ 2 ^ 17)
      (KEOK.zeroWork_eq (B := 0) (.pair (liftE2EExpr (Pt := Pt) σE) (liftE2EExpr (Pt := Pt) sidE))
        (by simp [isZeroWork, hσ0, hsid0]))
      ?_)
    (by omega)
  rw [← Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD.renExpr_eq_renameM]
  refine KEOK.renExpr (fun {_} v => match v with | .zero => .zero)
    (fsGuardInner_keok (MP := MP) (b := b) (qStart := qStart) (nIO := nIO) (nInst := nInst)
      (k := k) hWin hS hqF hFio hPt) ?_
  intro ρ₂ ⟨hP, hpsEq⟩ hρ₂
  cases ρ₂ with | cons ps ρ₁ =>
  have hdrv₂ : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (tightShp _ (kindDrvShp S ℓ nIO nInst k)) ps.1 := by
    simp only [envHd, envTl, Expr.eval] at hpsEq ⊢
    rw [hpsEq]; exact hσSat ρ₁ hP
  refine ⟨.cons ps .nil, hdrv₂, ⟨hρ₂.1, trivial⟩,
    (fun u v => by cases v with | zero => rfl | succ v => cases v),
    fun y hy hit hh => ?_⟩
  have hEv : (liftE2EExpr (Pt := Pt) (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (bhE2EGuardE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
      (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
      (.fst (.var .zero)) (.snd (.var .zero)))).eval (.cons ps .nil) = some hit := by
    rw [bhE2EGuardE_eq_let_ren]
    change ((fsGuardInner S ℓ Pt MP b qStart).renameM
      (fun {_} v => match v with | .zero => .zero)).eval
      (.cons (ps.1, ps.2) (.cons ps .nil)) = some hit
    rw [_root_.ReductionDsl.Expr.renameM_eval (fsGuardInner S ℓ Pt MP b qStart)
      (ρ₁ := .cons ps .nil) (fun _ v => by cases v with | zero => rfl | succ v => cases v), ← hy]
    exact hh
  exact bhE2EGuardE_hit_ik_lens _ _ _ _ _
    (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
    (.fst (.var .zero)) (.snd (.var .zero))
    (.cons ps .nil) hdrv₂ hEv

end GuardSection

/-! ## §5. `finishStartSlotE`, `finishSpkWithPqrClampedBodyE`, `initKemFailSessionTrackE2EE`, & `e_fs` -/

section Assembly

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)

local notation "QC" => compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
local notation "QDOM" => (fun _ _ => True)

omit [DecidableEq Pt] in
private theorem finishStartSlotE_keok (hℓ : ℓ < 10 ^ 6) {Γ : List (Ty (e2eSig ℓ))}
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
  dsimp only [finishStartSlotE, hdrOpkId, eLet, eCaseOpt, v, Ext.wk, liftE2EExpr, lift_idKeyOfPbytes,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  refine keok_mono (B := 0 + (2 ^ 27 + 3650000000))
    (KEOK.letE (KEOK.zeroWork_eq (B := 0) (.pair _ _) (by simp [isZeroWork, hg0, ha0])) ?_)
    (by norm_num)
  refine KEOK.caseOpt (Bbody := 3650000000)
    (KEOK.conseq ((extractDrKey32E_pb (MP := MP) hWin (.fst (.snd (.var .zero))) rfl).toKEOK)
      (fun ρ' ⟨hP, hpEq⟩ _ => by
        cases ρ' with | cons p ρ₀ =>
        simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar] at hpEq ⊢
        rw [hpEq]; exact (hkr ρ₀ hP).1)
      (fun _ _ _ _ _ => trivial) le_rfl)
    (KEOK.zeroWork (B := 3650000000) .none rfl (fun _ _ => trivial)) ?_
  refine KEOK.caseOpt (Bbody := 3580000000)
    (KEOK.conseq ((extractSpkSk32E_pb (MP := MP) hWin (.fst (.snd (.snd (.var (.succ .zero))))) rfl).toKEOK)
      (fun ρ' ⟨⟨hP, hpEq⟩, _⟩ _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨p, ρ₀⟩⟩
        simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr,
          Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar] at hpEq ⊢
        rw [hpEq]; exact (hkr ρ₀ hP).2)
      (fun _ _ _ _ _ => trivial) (by norm_num))
    (KEOK.zeroWork (B := 3580000000) .none rfl (fun _ _ => trivial)) ?_
  refine keok_triv
      (B := 80000000 + ((0 + (0 + (0 + (0 + (0 + (0 + 3500000000)))))) + 0))
      (KEOK.letE (Qb := fun _ _ => True)
      (((PureBnd.pair
        (PureBnd.pair
          (PureBnd.idKeyOfPbytes hWin (PureBnd.zeroWork hWin _ rfl) (fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨p, ρ₀⟩⟩⟩
            have h1 := (hik ρ₀ h.1.1.1).1
            have hpEq := h.1.1.2
            simp only [envHd, envTl, Expr.eval] at hpEq ⊢
            rw [hpEq]; exact h1))
          (PureBnd.idKeyOfPbytes hWin (PureBnd.zeroWork hWin _ rfl) (fun ρ h => by
            rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨p, ρ₀⟩⟩⟩
            have h2 := (hik ρ₀ h.1.1.1).2
            have hpEq := h.1.1.2
            simp only [envHd, envTl, Expr.eval] at hpEq ⊢
            rw [hpEq]; exact h2)))
        (PureBnd.zeroWork hWin _ rfl)).mono (B₂ := 80000000) (by norm_num)).toKEOK)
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
  apply initFixedSpkGsE_keok (S := S) (MP := MP) (Γ := _ :: _ :: _ :: _ :: _ :: Γ) hWin hℓ <;> rfl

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
        (decT := MP.sp.decT) (encT := MP.sp.encT)
        (finishSpkWithPqrClampedBodyE b qStart))
      (fun _ _ => True)
      (27200 * (fsGuardInner S ℓ Pt MP b qStart).cost + 4000000000) := by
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
        (k := qTot) (Γ := _ :: [spkBodyArgTy S ℓ]) hWin hS hqF hFio hPt (by rfl) (by rfl) ?_
      intro ρ' ⟨⟨hdrv, _, _⟩, hpEq⟩
      rcases ρ' with _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩
      simp only [envHd, envTl, Expr.eval, Env.get, liftE2EExpr,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar] at hpEq ⊢
      rw [hpEq]; exact hdrv
    · refine KEOK.caseOpt (Bbody := 0) (Qe := fun _ _ => True) ?_
        (KEOK.zeroWork (B := 0) _ rfl (fun _ _ => trivial)) ?_
      · refine finishStartSlotE_keok (S := S) (MP := MP) (Γ := _ :: _ :: [spkBodyArgTy S ℓ]) hWin hℓ (by rfl) (by rfl)
          (fun ρ h => by rcases ρ with _ | ⟨hit, _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩⟩; exact h.2 hit rfl)
          (fun ρ h => ⟨by
            rcases ρ with _ | ⟨hit, _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩⟩
            have h1 := h.1.1.2.1; have hpEq := h.1.2
            simp only [Expr.eval, envHd, envTl] at hpEq ⊢
            rw [hpEq]; exact h1,
            by
            rcases ρ with _ | ⟨hit, _ | ⟨p, _ | ⟨arg, ρ₀⟩⟩⟩
            have h2 := h.1.1.2.2; have hpEq := h.1.2
            simp only [Expr.eval, envHd, envTl] at hpEq ⊢
            rw [hpEq]; exact h2⟩)
      · dsimp only [drvSetInstsAndMetaE, listSnocE, eLet, v, Ext.wk, drvBase, drvCorrPrins,
          drvRevSpks, drvInsts, drvInstMeta, liftE2EExpr]
        refine PureBnd.toKEOK_post (B := 0) ?_ (fun _ _ => trivial)
        refine PureBnd.conseq (P₁ := fun _ => True) (B₁ := 0) ?_ (fun _ _ => trivial) le_rfl
        exact PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
          (PureBnd.letE
            (PureBnd.pair (PureBnd.zeroWork hWin _ rfl)
              (PureBnd.pair
                (PureBnd.appendL _ hF1 (PureBnd.zeroWork hWin _ rfl)
                  (PureBnd.cons (PureBnd.zeroWork hWin _ rfl) (PureBnd.zeroWork hWin .nil rfl)
                    (fun _ _ => fits_of_lt64 hWin (by dsimp only [Expr.eval, List.length]; norm_num))))
                (PureBnd.appendL _ hF1 (PureBnd.zeroWork hWin _ rfl)
                  (PureBnd.cons (PureBnd.zeroWork hWin _ rfl) (PureBnd.zeroWork hWin .nil rfl)
                    (fun _ _ => fits_of_lt64 hWin (by dsimp only [Expr.eval, List.length]; norm_num))))))
            (PureBnd.zeroWork hWin _ rfl))
  · refine KEOK.caseOpt (Bbody := 0) (Qe := fun _ _ => True) ?_
      (KEOK.zeroWork (B := 0) .none rfl (fun _ _ => trivial))
      (KEOK.zeroWork (B := 0) _ rfl (fun _ _ => trivial))
    refine KEOK.conseq
      ((extractDrKey32E_pb (MP := MP) (Γ := [spkBodyArgTy S ℓ]) hWin
        (.fst (.snd (.snd (.snd (.var .zero))))) rfl).toKEOK)
      (fun ρ hP _ => by cases ρ with | cons x _ => exact hP.2.1)
      (fun _ _ _ _ _ => trivial) le_rfl

omit [DecidableEq Pt] in
/-- `initKemFailSessionTrackE2EE (.var .zero)` at budget `1,220,000,000`. -/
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

/-- Closed `KEOK` certificate on `e_fs` under `EnvSat (aEnc ℓ Pt) (ε_fs S ℓ nIO qTot)`. -/
private theorem e_fs_keok (hℓ : ℓ < 10 ^ 6) {b : QueryBudget} {nIO qStart qTot : ℕ}
    (hS : SetupFits32 S) (hqF1 : Fits w (min b.q_on b.q_total + 1))
    (hFio : Fits w (w * (nIO + 2 ^ 20))) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    KEOK S ℓ w (2 ^ 17) MP hWin QC QDOM
      (EnvSat (aEnc ℓ Pt) (ε_fs S ℓ (Pt := Pt) nIO qTot))
      (e_fs S ℓ Pt MP b qStart) (fun _ _ => True)
      (27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000) := by
  have hqF : Fits w (onlineClampedBudget b).q_total :=
    fits_mono hqF1 (Nat.le_succ _)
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
              dsimp only [tightShp, kindReachShp] at hD
              rw [hDrvEq] at hD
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

/-- **Direct Compositional `FinishStartCert` at `compKindQueryCode17` (`Q_dom := True`):**
budget `27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000`,
superseding the 56-file manual `fsTree`/`gWalk` chain. -/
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

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindFs
