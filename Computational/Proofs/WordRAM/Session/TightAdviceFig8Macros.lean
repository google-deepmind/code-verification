/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import compileSm/Cka/Prng/Fs* and shallow ops appear in exported transfer theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core  -- proof-setup: allow-public-import qfCompLen/qfExprLen/fig8SmallHmacOpB/dynFig8SingleRed appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceQC  -- proof-setup: allow-public-import f8ChalTagLen/dfChalTagLen appear in exported XS transfer theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight  -- proof-setup: allow-public-import cWeight/eWeight appear in exported ckaCW transfer theorems
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-!
# Tight Macro & Single-Session Transfer Bounds for `Fig8` / `OuterDF` (`Session/TightAdviceFig8Macros`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Supplies:
* **§1 `RedOps (fun o => fig8SmallHmacOpB o = true)`** for all single-session `compile{Sm,Cka,Prng,Fs}{,DF}Atomic`
  compilers, `dummyFig8Sm{,DF}Red`, and `dynFig8SingleRed`.
* **§2 `sm*` exact `qFree`-aware bounds** (`smQOp`, `smTOpL`, `smMOpL`, `smOpW`, `smSampL`,
  `smQueryL`, `smDFQueryL`) and `XS` transfer theorems `dynFig8SingleRed_compileSm{,DF}Atomic_tight`.
* **§3 `cka*` exact bounds**:
  - `ckaCW` / `ckaEW` (`cWeight ckaOpL ckaOpW`) and `M1` single-session transfer theorems
    `dynFig8SingleRed_compile{Cka,Prng,Fs}{,DF}Atomic_cw_le` (for all 11 single-session `M1` reds).
  - `qFree`-aware `CKAOp` tables (`ckaQOp`, `ckaTOpL`, `ckaMOpL`, `ckaOpW`, `ckaVarC`) for the 3
    multi-session FS router reductions (`redFSAuth`, `B_fs`, `B_fs_u`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaIface ckaSMCodec ckaSMCodecDF)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface prngIface prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (SMOp SMSamp smCodec smCodecDF smIface smIfaceDF)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSymOp Comp CostedReduction Expr GameCodec
  Iface Ops SMTag SMTagDF Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface
  fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr
  ckaInitAExpr ckaInitBExpr ckaRecvExpr ckaSendExpr defaultEExpr eqEExpr eqMExpr eqPtExpr
  fsInitRecvExpr fsInitSendExpr fsRecvExpr fsSendExpr idKeyLitExpr lamIExpr lctEqBody lPubOfExpr
  opGrp opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr prngInitExpr prngUpExpr
  smBlankExpr smEqCtExpr unitsPowExpr)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (fig8Tbl sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters ckaToFig8Adapters
  fig8AdaptQ fig8AdaptQDF fig8AdaptR fig8AdaptRDF fig8SplitIn smDFToFig8Adapters smToFig8Adapters)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro ckaPureAuxBundle
  ckaSampMacro compileCkaAtomic compileCkaDFAtomic compileFsAtomic compileFsDFAtomic
  compilePrngAtomic compilePrngDFAtomic compileSmAtomic compileSmDFAtomic fig8CkaOpsShallow
  fig8SmOpsShallow fsPureAuxBundle fsSampMacro prngPureAuxBundle prngSampMacro smDFPureAuxBundle
  smDFSampMacro smOpMacro smPureAuxBundle smSampMacro)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW exprLitW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8SingleRed dynPureAuxBind
  dynPureAuxInit mkInitOnlyDynRed)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (compOps_compilePureAuxComp
  exprOps_compilePureAuxExpr redOps_compilePureAuxRed redOps_guardRed)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsC inlOpsE ptStbl
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compLitW_renameM' compOpW_mono
  compOpW_renameM exprLitW_renameM exprOpW_mono exprOpW_renameM isCompMFTbl0Op liftCompLen
  liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight sessOpLenTight sessOpWTight
  tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (compOpW_inlOpsC
  dynFig8SingleRed_litW_le dynFig8SingleRed_sessBase_fig8CW_le exprQFree
  liftCompLen_compilePureAuxComp_le_qf liftExprLen_compilePureAuxExpr_le_qf qfCompLen qfExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compSQWeight compVarCount exprVarCount
  exprVarCount_renameM liftCompLen_inlOpsC liftCompLen_renameM liftExprLen_inlOpsE
  liftExprLen_renameM macroCompLen macroExprLen macroExprLen_renameM qFree_inlOpsE qFree_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (dfChalTagLen f8ChalTagLen)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (fig8CW fig8EW fig8SharpOpMacroLDyn
  fig8SharpOpWCap sessBaseTagLenSharp sessGrpTagLenSharp sessOpWTight_le_sharp sessSymTagLenSharp
  sharpPureOpMacroLDyn sharpPureOpWCap sharpSampM)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight eWeight eWeight_renameM
  cWeight_renameM)

namespace Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros

/-! ## §1. `fig8SmallHmacOpB` Preservation for Single-Session Compilers & `dynFig8SingleRed` -/

section SmallHmacSingle

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

private abbrev SmHmac (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop :=
  fun o => fig8SmallHmacOpB o = true

private theorem exprOps_pkLitExpr_sh {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) :=
  ⟨rfl, ⟨rfl, trivial⟩⟩

private theorem exprOps_idKeyLitExpr_sh {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) :=
  ⟨rfl, ⟨rfl, trivial⟩⟩

private theorem exprOps_optBytesEqExpr_sh {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32)))
    (hx : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) x)
    (hy : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) y) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨trivial, trivial⟩⟩⟩⟩

private theorem exprOps_optPtEqExpr_sh {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt ReductionDsl.PtT))
    (hx : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) x)
    (hy : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) y) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (optPtEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, ⟨rfl, ⟨trivial, trivial⟩⟩⟩⟩

private theorem exprOps_lPubOfExpr_sh {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.wireSaltCtT)
    (hc : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) cV) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) :=
  ⟨hc, ⟨⟨rfl, ⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩⟩⟩, trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem exprOps_chainGenExpr_sh {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.BV256)
    (hck : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) ck) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (chainGenExpr ℓ Pt C Dh encPt encT lam ck) := by
  refine ⟨hck, ⟨?_, ⟨trivial, ⟨rfl, trivial⟩⟩⟩, ⟨?_, ⟨trivial, ⟨rfl, trivial⟩⟩⟩⟩ <;>
    (dsimp only [SmHmac, fig8SmallHmacOpB]; decide)

private theorem exprOps_unitsPowExpr_sh :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨exprOps_unitsPowExpr_sh k, ⟨trivial, trivial⟩⟩

private theorem exprOps_aeadEncExpr_sh :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadEncExpr, opPure, opPtEncPk, opSym, ExprOps]
  refine ⟨⟨rfl, ⟨trivial, ⟨⟨rfl, trivial⟩, trivial⟩⟩⟩,
    ⟨⟨rfl, ⟨⟨⟨rfl, trivial⟩, ⟨⟨trivial, exprOps_pkLitExpr_sh _, ⟨rfl, trivial⟩⟩,
      ⟨⟨rfl, ⟨trivial, trivial⟩⟩, trivial⟩⟩⟩,
      ⟨⟨rfl, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨trivial, ⟨trivial,
        ⟨⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩,
         ⟨⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩⟩⟩⟩⟩⟩,
     ⟨⟨⟨rfl, ⟨⟨⟨rfl, trivial⟩, trivial⟩, trivial⟩⟩,
       ⟨rfl, ⟨rfl, ⟨rfl, ⟨⟨⟨rfl, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩, trivial⟩⟩⟩

private theorem exprOps_aeadDecExpr_sh :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadDecExpr, opPure, opPtEncPk, opSym, ExprOps]
  refine ⟨⟨rfl, ⟨trivial, trivial⟩⟩,
    ⟨⟨rfl, ⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩⟩⟩, trivial,
      ⟨⟨rfl, ⟨trivial, ⟨⟨rfl, trivial⟩, trivial⟩⟩⟩,
        ⟨⟨⟨rfl, ⟨⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩⟩,
            ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩,
              ⟨⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩⟩⟩⟩,
          ⟨⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩⟩,
           ⟨⟨rfl, ⟨trivial, ⟨trivial, exprOps_pkLitExpr_sh _, ⟨rfl, trivial⟩⟩⟩⟩,
            ⟨⟨rfl, ⟨trivial, ⟨rfl, ⟨trivial, trivial⟩⟩⟩⟩,
             ⟨⟨rfl, ⟨trivial, trivial⟩⟩,
              ⟨⟨rfl, ⟨trivial, trivial⟩⟩,
               exprOps_optBytesEqExpr_sh _ _ trivial trivial⟩⟩⟩⟩⟩⟩,
         ⟨rfl, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩⟩⟩,
    trivial⟩

private theorem exprOps_lctEqBody_sh {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT)
    (h1 : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) c1)
    (h2 : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) c2) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) :=
  ⟨⟨h1, h2⟩, ⟨rfl, ⟨h1, h2⟩⟩, ⟨rfl, ⟨h1, h2⟩⟩, ⟨rfl, ⟨h1, h2⟩⟩⟩

private theorem exprOps_smOpMacro_sh (o : SMOp) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt => trivial
  | eqMsg =>
      exact ⟨⟨rfl, ⟨trivial, trivial⟩⟩, ⟨rfl, ⟨trivial, trivial⟩⟩, ⟨rfl, ⟨trivial, trivial⟩⟩,
        exprOps_optBytesEqExpr_sh _ _ trivial trivial, ⟨rfl, ⟨trivial, trivial⟩⟩⟩
  | eqCt =>
      exact ⟨⟨trivial, trivial⟩, exprOps_optPtEqExpr_sh _ _ trivial trivial,
        exprOps_lctEqBody_sh _ _ trivial trivial⟩
  | blank => exact ⟨trivial, ⟨rfl, trivial⟩⟩

theorem exprOps_ckaOpMacro_smallHmac (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fun o' => fig8SmallHmacOpB o' = true)
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩⟩
  | ckaInitB | prngInit => trivial
  | ckaSend =>
      exact ⟨trivial,
        ⟨trivial, ⟨⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩⟩, ⟨rfl, ⟨trivial, trivial⟩⟩⟩⟩,
        ⟨trivial, ⟨⟨rfl, ⟨trivial, ⟨rfl, trivial⟩⟩⟩, ⟨rfl, trivial⟩⟩⟩⟩
  | ckaReceive =>
      exact ⟨trivial, ⟨trivial, ⟨rfl, trivial⟩⟩, ⟨trivial, ⟨rfl, ⟨trivial, trivial⟩⟩⟩⟩
  | prngUp => exact ⟨rfl, ⟨rfl, trivial⟩⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, ⟨trivial, trivial⟩⟩
  | fsSend =>
      refine ⟨exprOps_chainGenExpr_sh _ trivial,
        ⟨⟨trivial, ⟨trivial, trivial⟩⟩,
         ⟨⟨trivial, trivial⟩,
          ⟨⟨trivial, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩,
           (exprOps_renameM _ _).2 exprOps_aeadEncExpr_sh⟩⟩⟩⟩
  | fsReceive B =>
      refine ⟨exprOps_lPubOfExpr_sh _ trivial, trivial,
        ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩,
          ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩,
           ⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, exprOps_unitsPowExpr_sh 15⟩,
             ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
             ⟨exprOps_chainGenExpr_sh _ trivial,
              ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩⟩,
            ⟨exprOps_chainGenExpr_sh _ trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩,
           trivial⟩,
          ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial, ⟨⟨trivial, trivial⟩, trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩,
         trivial,
         ⟨⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩,
           (exprOps_renameM _ _).2 exprOps_aeadDecExpr_sh⟩,
          trivial,
          ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩
  | eqT | eqI | lamI => exact ⟨rfl, trivial⟩
  | eqM =>
      exact ⟨⟨rfl, ⟨trivial, trivial⟩⟩, ⟨rfl, ⟨trivial, trivial⟩⟩, ⟨rfl, ⟨trivial, trivial⟩⟩,
        exprOps_optBytesEqExpr_sh _ _ trivial trivial, ⟨rfl, ⟨trivial, trivial⟩⟩⟩
  | eqE => exact exprOps_lctEqBody_sh _ _ trivial trivial
  | defaultE => exact ⟨trivial, ⟨⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩, ⟨rfl, trivial⟩⟩⟩

private theorem exprOps_fig8SplitIn_sh (idOf : Party → IdentityKey) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, exprOps_idKeyLitExpr_sh _, exprOps_idKeyLitExpr_sh _⟩

private theorem exprOps_fig8AdaptQ_sh :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptQ ℓ Pt C Dh encPt encT lam) :=
  ⟨trivial, trivial, ⟨trivial, trivial, ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩⟩⟩

private theorem exprOps_fig8AdaptR_sh :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptR ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptR, ExprOps]; repeat' constructor

private theorem exprOps_fig8AdaptQDF_sh :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) :=
  ⟨trivial, trivial, ⟨trivial, trivial, ⟨trivial, trivial, ⟨trivial, trivial, ⟨trivial, trivial, trivial⟩⟩⟩⟩⟩

private theorem exprOps_fig8AdaptRDF_sh :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  dsimp only [fig8AdaptRDF, ExprOps]; repeat' constructor

theorem redOps_compileSmAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      exprOps_smOpMacro_sh
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQ_sh exprOps_fig8AdaptR_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_compileSmDFAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      exprOps_smOpMacro_sh
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQDF_sh exprOps_fig8AdaptRDF_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_compileCkaAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro_smallHmac idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQ_sh exprOps_fig8AdaptR_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_compileCkaDFAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro_smallHmac idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQDF_sh exprOps_fig8AdaptRDF_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_compilePrngAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro_smallHmac idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQ_sh exprOps_fig8AdaptR_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_compilePrngDFAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro_smallHmac idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQDF_sh exprOps_fig8AdaptRDF_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_compileFsAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro_smallHmac idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQ_sh exprOps_fig8AdaptR_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_compileFsDFAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ R
      (exprOps_ckaOpMacro_smallHmac idOf B0)
      (fun s => by cases s <;> trivial)
      (fun g => by cases g <;> trivial)
      (exprOps_fig8SplitIn_sh idOf) trivial exprOps_fig8AdaptQDF_sh exprOps_fig8AdaptRDF_sh
      trivial trivial)
    trivial trivial trivial

theorem redOps_dummyFig8SmRed_smallHmac {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam I) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem redOps_dummyFig8SmDFRed_smallHmac {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) :
    RedOps (fun o => fig8SmallHmacOpB o = true)
      (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam I) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

private theorem compOps_dynPureAuxInit_smallHmac {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [.unit] t)
    (hc : CompOps (fun o => fig8SmallHmacOpB o = true) c) :
    CompOps (fun o => fig8SmallHmacOpB o = true) (dynPureAuxInit c) := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
          · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM tail _).2 hc.2⟩
          · exact ⟨trivial, (compOps_renameM (.bind (.ret e₁) tail) _).2 hc⟩
      | _ =>
          dsimp only [dynPureAuxInit]
          exact ⟨trivial, (compOps_renameM _ _).2 hc⟩
  | _ =>
      dsimp only [dynPureAuxInit]
      exact ⟨trivial, (compOps_renameM _ _).2 hc⟩

theorem redOps_dynFig8SingleRed_smallHmac {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I G Cd .unit aIn aOut out}
    (h : RedOps (fun o => fig8SmallHmacOpB o = true) R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (dynFig8SingleRed R) :=
  ⟨compOps_dynPureAuxInit_smallHmac R.init h.1, h.2.1, h.2.2⟩

end SmallHmacSingle

/-! ## §2. `PureAuxMacroLift` `compOpW` / `compLitW` / `dynPureAuxInit` Generic Helpers -/

section PureAuxGeneric

private theorem exprOpW_compilePureAuxExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opW₂ : O₂.Op → ℕ) (opW₁ : O₁.Op → ℕ)
    (hOp : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprOpW opW₂ (compilePureAuxExpr M e) ≤ exprOpW opW₁ e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => by
      have iha := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp a
      have ho := hOp o
      dsimp only [compilePureAuxExpr, callPureMacroAux, exprOpW]
      rw [exprOpW_renameM]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp a
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp b
      dsimp only [compilePureAuxExpr, exprOpW]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp a
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp b
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp c
      dsimp only [compilePureAuxExpr, exprOpW]; omega

theorem compOpW_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opW₂ : O₂.Op → ℕ) (opW₁ : O₁.Op → ℕ)
    (hOp : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hSamp : ∀ s, compOpW opW₂ (M.sampMacro s) = 0)
    (hQuery : ∀ g, compOpW opW₂ (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureAuxComp M c) ≤ compOpW opW₁ c
  | _, _, .ret e => exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp e
  | _, _, .bind c k => by
      have := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOp hSamp hQuery c
      have := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOp hSamp hQuery k
      dsimp only [compilePureAuxComp, compOpW]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp b
      have := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOp hSamp hQuery c
      have := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOp hSamp hQuery d
      dsimp only [compilePureAuxComp, compOpW]; omega
  | _, _, .sample s e => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp e
      have hs := hSamp s
      dsimp only [compilePureAuxComp, callMacroAux, compOpW]
      rw [compOpW_renameM]; omega
  | _, _, .query g e => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp e
      have hq := hQuery g
      dsimp only [compilePureAuxComp, callMacroAux, compOpW]
      rw [compOpW_renameM]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp e
      have := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOp hSamp hQuery b
      dsimp only [compilePureAuxComp, compOpW]; omega
  | _, _, .consumeFirstM _ l p mk => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp l
      have := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOp hSamp hQuery p
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp mk
      dsimp only [compilePureAuxComp, compOpW]; omega
  | _, _, .foldM _ l z f => by
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp l
      have := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOp z
      have := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOp hSamp hQuery f
      dsimp only [compilePureAuxComp, compOpW]; omega

private theorem exprLitW_compilePureAuxExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hOp : ∀ o, exprLitW (M.opMacro o) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprLitW (compilePureAuxExpr M e) = exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [compilePureAuxExpr, callPureMacroAux, exprLitW]
      rw [exprLitW_renameM, hOp o, exprLitW_compilePureAuxExpr_le M hOp a]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
      dsimp only [compilePureAuxExpr, exprLitW]; rw [exprLitW_compilePureAuxExpr_le M hOp a]
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => exprLitW_compilePureAuxExpr_le M hOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [compilePureAuxExpr, exprLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp a, exprLitW_compilePureAuxExpr_le M hOp b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [compilePureAuxExpr, exprLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp a, exprLitW_compilePureAuxExpr_le M hOp b,
        exprLitW_compilePureAuxExpr_le M hOp c]

private theorem compLitW_compilePureAuxComp_eq {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hOp : ∀ o, exprLitW (M.opMacro o) = 0)
    (hSamp : ∀ s, compLitW (M.sampMacro s) = 0)
    (hQuery : ∀ g, compLitW (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLitW (compilePureAuxComp M c) = compLitW c
  | _, _, .ret e => exprLitW_compilePureAuxExpr_le M hOp e
  | _, _, .bind c k => by
      dsimp only [compilePureAuxComp, compLitW]
      rw [compLitW_compilePureAuxComp_eq M hOp hSamp hQuery c,
        compLitW_compilePureAuxComp_eq M hOp hSamp hQuery k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureAuxComp, compLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp b,
        compLitW_compilePureAuxComp_eq M hOp hSamp hQuery c,
        compLitW_compilePureAuxComp_eq M hOp hSamp hQuery d]
  | _, _, .sample s e => by
      dsimp only [compilePureAuxComp, callMacroAux, compLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp e, compLitW_renameM', hSamp s]; omega
  | _, _, .query g e => by
      dsimp only [compilePureAuxComp, callMacroAux, compLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp e, compLitW_renameM', hQuery g]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureAuxComp, compLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp e,
        compLitW_compilePureAuxComp_eq M hOp hSamp hQuery b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureAuxComp, compLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp l,
        compLitW_compilePureAuxComp_eq M hOp hSamp hQuery p,
        exprLitW_compilePureAuxExpr_le M hOp mk]
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureAuxComp, compLitW]
      rw [exprLitW_compilePureAuxExpr_le M hOp l, exprLitW_compilePureAuxExpr_le M hOp z,
        compLitW_compilePureAuxComp_eq M hOp hSamp hQuery f]

private theorem liftCompLen_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ ι' : Type} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    (I₂ : Iface (atomicSig ℓ Pt) T₂) (E : TEmbed T₂ T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ) (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    liftCompLen I₂ E tbl stbl opL sL qL (dynPureAuxInit c) ≤
      liftCompLen I₂ E tbl stbl opL sL qL c + 50 := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
          · simp only [liftCompLen, liftExprLen, qFree, tightExprLen, Expr.v0, Bool.and_true,
              ↓reduceIte, liftCompLen_renameM]; omega
          · simp only [liftCompLen, liftExprLen, qFree, tightExprLen, Expr.v0,
              ↓reduceIte, liftCompLen_renameM]; omega
      | _ =>
          simp only [dynPureAuxInit, liftCompLen, liftExprLen, qFree, tightExprLen, Expr.v0,
            ↓reduceIte, liftCompLen_renameM]; omega
  | _ =>
      simp only [dynPureAuxInit, liftCompLen, liftExprLen, qFree, tightExprLen, Expr.v0,
        ↓reduceIte, liftCompLen_renameM]; omega

private theorem compOpW_dynPureAuxInit_le' {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    (opW : O₂.Op → ℕ) {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    compOpW opW (dynPureAuxInit c) ≤ compOpW opW c := by
  cases c with
  | bind c₁ tail =>
      cases c₁ with
      | ret e₁ =>
          dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
          · simp only [compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega
          · simp only [compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega
      | _ => simp only [dynPureAuxInit, compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega
  | _ => simp only [dynPureAuxInit, compOpW, exprOpW, Expr.v0, compOpW_renameM]; omega

private theorem eWeight_compilePureAuxExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL₂ opW₂ : O₂.Op → ℕ) (opL₁ opW₁ : O₁.Op → ℕ)
    (hOpL : ∀ o, macroExprLen opL₂ (M.opMacro o) + 6 ≤ opL₁ o)
    (hOpW : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      eWeight opL₂ opW₂ (compilePureAuxExpr M e) ≤ eWeight opL₁ opW₁ e := by
  have hL : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      macroExprLen opL₂ (compilePureAuxExpr M e) ≤ macroExprLen opL₁ e := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
    | op o a iha =>
        have ho := hOpL o
        dsimp only [compilePureAuxExpr, callPureMacroAux, macroExprLen]
        rw [macroExprLen_renameM]; omega
    | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
    | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
        dsimp only [compilePureAuxExpr, macroExprLen]; omega
    | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
    | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
    | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
    | letE _ _ iha ihb => dsimp only [compilePureAuxExpr, macroExprLen]; omega
    | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
    | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
        dsimp only [compilePureAuxExpr, macroExprLen]; omega
  intro Γ t e
  have hl := hL e
  have hw := exprOpW_compilePureAuxExpr_le M opW₂ opW₁ hOpW e
  dsimp only [eWeight]; omega

private theorem cWeight_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL₂ opW₂ : O₂.Op → ℕ) (sL₂ : I₂.smp.Samp → ℕ)
    (qL₂ : I₂.Tag → ℕ) (opL₁ opW₁ : O₁.Op → ℕ) (sL₁ : I₁.smp.Samp → ℕ) (qL₁ : I₁.Tag → ℕ)
    (hOpL : ∀ o, macroExprLen opL₂ (M.opMacro o) + 6 ≤ opL₁ o)
    (hOpW : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hSL : ∀ s, macroCompLen opL₂ sL₂ qL₂ (M.sampMacro s) + 6 ≤ sL₁ s)
    (hSW : ∀ s, compOpW opW₂ (M.sampMacro s) = 0)
    (hQL : ∀ g, macroCompLen opL₂ sL₂ qL₂ (M.queryMacro g) + 6 ≤ qL₁ g)
    (hQW : ∀ g, compOpW opW₂ (M.queryMacro g) = 0) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      cWeight opL₂ opW₂ sL₂ qL₂ (compilePureAuxComp M c) ≤ cWeight opL₁ opW₁ sL₁ qL₁ c := by
  have hEL : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      macroExprLen opL₂ (compilePureAuxExpr M e) ≤ macroExprLen opL₁ e := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
    | op o a iha =>
        have ho := hOpL o
        dsimp only [compilePureAuxExpr, callPureMacroAux, macroExprLen]
        rw [macroExprLen_renameM]; omega
    | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
    | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
        dsimp only [compilePureAuxExpr, macroExprLen]; omega
    | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
    | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
    | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
    | letE _ _ iha ihb => dsimp only [compilePureAuxExpr, macroExprLen]; omega
    | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
    | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
        dsimp only [compilePureAuxExpr, macroExprLen]; omega
  have hCL : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      macroCompLen opL₂ sL₂ qL₂ (compilePureAuxComp M c) ≤ macroCompLen opL₁ sL₁ qL₁ c := by
    intro Γ t c
    induction c with
    | ret e => exact hEL e
    | bind _ _ ihc ihk => dsimp only [compilePureAuxComp, macroCompLen]; omega
    | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
        have := hEL b; dsimp only [compilePureAuxComp, macroCompLen]; omega
    | sample s e =>
        have := hEL e; have := hSL s
        dsimp only [compilePureAuxComp, callMacroAux, macroCompLen]
        rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]; omega
    | query g e =>
        have := hEL e; have := hQL g
        dsimp only [compilePureAuxComp, callMacroAux, macroCompLen]
        rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM]; omega
    | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
        have := hEL e; dsimp only [compilePureAuxComp, macroCompLen]; omega
    | consumeFirstM _ l _ mk ihp =>
        have := hEL l; have := hEL mk; dsimp only [compilePureAuxComp, macroCompLen]; omega
    | foldM _ l z _ ihf =>
        have := hEL l; have := hEL z; dsimp only [compilePureAuxComp, macroCompLen]; omega
  intro Γ t c
  have hl := hCL c
  have hw := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOpW hSW hQW c
  dsimp only [cWeight]; omega

end PureAuxGeneric

/-! ## §3. Exact `Fig8Atomic` Sub-Expression Bounds -/

section AtomicExprBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

@[expose] def f8OpL {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → ℕ
  | .inl (.inl p) => pureOpLenTight p
  | _ => 0

@[expose] def f8OpW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → ℕ
  | .inl (.inl p) => pureOpWTight ℓ p
  | _ => 0

abbrev f8Tbl {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} :
    OpQTbl (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  fig8Tbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C Dh encPt encT lam

@[expose] def f8OpQL {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt}
    (g : {o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op //
      (f8Tbl (W := W) o).isSome = true}) : ℕ :=
  match g.1 with
  | .inl (.inl _) => 1100
  | .inl (.inr (.inl _)) => 200
  | .inl (.inr (.inr o)) => sessSymTagLenSharp o
  | .inr o => sessGrpTagLenSharp o

private theorem qFree_pkLitExpr {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = true := by
  dsimp only [pkLitExpr, opPure, qFree, f8Tbl, fig8Tbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none']
  rfl

private theorem tightExprLen_pkLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = 192 := by
  dsimp only [pkLitExpr, opPure, tightExprLen, f8OpL, pureOpLenTight, isCompMFTbl0Op]
  rfl

private theorem macroExprLen_pkLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = 216 := by
  dsimp only [pkLitExpr, opPure, macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn,
    pureOpLenTight, isCompMFTbl0Op]
  rfl

private theorem exprOpW_pkLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = 7010 := by
  dsimp only [pkLitExpr, opPure, exprOpW, f8OpW, pureOpWTight]

private theorem exprOpW_sharp_pkLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    exprOpW (fig8SharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = 7010 := by
  dsimp only [pkLitExpr, opPure, exprOpW, fig8SharpOpWCap, sharpPureOpWCap, pureOpWTight]

private theorem exprVarCount_pkLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    exprVarCount (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = 0 := rfl

private theorem qFree_idKeyLitExpr {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) = true := by
  dsimp only [idKeyLitExpr, opPure, qFree, f8Tbl, fig8Tbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none']
  rfl

private theorem tightExprLen_idKeyLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) = 192 := by
  dsimp only [idKeyLitExpr, opPure, tightExprLen, f8OpL, pureOpLenTight, isCompMFTbl0Op]
  rfl

private theorem macroExprLen_idKeyLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) = 216 := by
  dsimp only [idKeyLitExpr, opPure, macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn,
    pureOpLenTight, isCompMFTbl0Op]
  rfl

private theorem exprOpW_idKeyLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) = 7010 := by
  dsimp only [idKeyLitExpr, opPure, exprOpW, f8OpW, pureOpWTight]

private theorem exprOpW_sharp_idKeyLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    exprOpW (fig8SharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) = 7010 := by
  dsimp only [idKeyLitExpr, opPure, exprOpW, fig8SharpOpWCap, sharpPureOpWCap, pureOpWTight]

private theorem qFree_optBytesEqExpr {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32)))
    (hx : qFree (f8Tbl (W := W)) x = true)
    (hy : qFree (f8Tbl (W := W)) y = true) :
    qFree (f8Tbl (W := W)) (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) = true := by
  dsimp only [optBytesEqExpr, opPure, qFree]
  rw [qFree_renameM, hx, hy]; rfl

private theorem tightExprLen_optBytesEqExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32))) :
    tightExprLen f8OpL (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) ≤
      tightExprLen f8OpL x + 2 * tightExprLen f8OpL y + 220 := by
  dsimp only [optBytesEqExpr, opPure, tightExprLen, f8OpL, pureOpLenTight, isCompMFTbl0Op]
  rw [tightExprLen_renameM]; simp only [↓reduceIte]; omega

private theorem macroExprLen_optBytesEqExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32))) :
    macroExprLen fig8SharpOpMacroLDyn (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) ≤
      macroExprLen fig8SharpOpMacroLDyn x + 2 * macroExprLen fig8SharpOpMacroLDyn y + 320 := by
  dsimp only [optBytesEqExpr, opPure, macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn,
    pureOpLenTight, isCompMFTbl0Op]
  rw [macroExprLen_renameM]; simp only [↓reduceIte]; omega

private theorem exprOpW_optBytesEqExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32))) :
    exprOpW f8OpW (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) =
      exprOpW f8OpW x + 2 * exprOpW f8OpW y + 88 := by
  dsimp only [optBytesEqExpr, opPure, exprOpW, f8OpW, pureOpWTight]
  rw [exprOpW_renameM]; omega

private theorem exprOpW_sharp_optBytesEqExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32))) :
    exprOpW fig8SharpOpWCap (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) =
      exprOpW fig8SharpOpWCap x + 2 * exprOpW fig8SharpOpWCap y + 88 := by
  dsimp only [optBytesEqExpr, opPure, exprOpW, fig8SharpOpWCap, sharpPureOpWCap, pureOpWTight]
  rw [exprOpW_renameM]; omega

private theorem exprVarCount_optBytesEqExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (ReductionDsl.B 32))) :
    exprVarCount (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) =
      exprVarCount x + 2 * exprVarCount y + 2 := by
  dsimp only [optBytesEqExpr, opPure, exprVarCount]
  rw [exprVarCount_renameM]; omega

private theorem qFree_lctEqBody {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT)
    (h1 : qFree (f8Tbl (W := W)) c1 = true)
    (h2 : qFree (f8Tbl (W := W)) c2 = true) :
    qFree (f8Tbl (W := W)) (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) = true := by
  dsimp only [lctEqBody, opPure, qFree]; rw [h1, h2]; rfl

private theorem tightExprLen_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT) :
    tightExprLen f8OpL (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) ≤
      4 * tightExprLen f8OpL c1 + 4 * tightExprLen f8OpL c2 + 560 := by
  dsimp only [lctEqBody, opPure, tightExprLen, f8OpL, pureOpLenTight, isCompMFTbl0Op]
  simp only [↓reduceIte]; omega

private theorem macroExprLen_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT) :
    macroExprLen fig8SharpOpMacroLDyn (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) ≤
      4 * macroExprLen fig8SharpOpMacroLDyn c1 + 4 * macroExprLen fig8SharpOpMacroLDyn c2 + 960 := by
  dsimp only [lctEqBody, opPure, macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn,
    pureOpLenTight, isCompMFTbl0Op]
  simp only [↓reduceIte]; omega

private theorem exprOpW_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT) :
    exprOpW f8OpW (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) =
      4 * exprOpW f8OpW c1 + 4 * exprOpW f8OpW c2 + 264 := by
  dsimp only [lctEqBody, opPure, exprOpW, f8OpW, pureOpWTight]; omega

private theorem exprOpW_sharp_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT) :
    exprOpW fig8SharpOpWCap (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) =
      4 * exprOpW fig8SharpOpWCap c1 + 4 * exprOpW fig8SharpOpWCap c2 + 264 := by
  dsimp only [lctEqBody, opPure, exprOpW, fig8SharpOpWCap, sharpPureOpWCap, pureOpWTight]; omega

private theorem exprVarCount_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))}
    (c1 c2 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.lctT) :
    exprVarCount (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) =
      4 * exprVarCount c1 + 4 * exprVarCount c2 := by
  dsimp only [lctEqBody, opPure, exprVarCount]; omega

private theorem macroExprLen_unitsPowExpr :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) = 79 * k + 67
  | 0, _ => rfl
  | k + 1, _ => by
      dsimp only [unitsPowExpr, macroExprLen]
      rw [macroExprLen_unitsPowExpr k]; omega

private theorem exprOpW_unitsPowExpr :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) = 0
  | 0, _ => rfl
  | k + 1, _ => by dsimp only [unitsPowExpr, exprOpW]; rw [exprOpW_unitsPowExpr k]

private theorem exprOpW_sharp_unitsPowExpr :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      exprOpW (fig8SharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) = 0
  | 0, _ => rfl
  | k + 1, _ => by dsimp only [unitsPowExpr, exprOpW]; rw [exprOpW_sharp_unitsPowExpr k]

private theorem exprVarCount_unitsPowExpr :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      exprVarCount (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) = 2 * k
  | 0, _ => rfl
  | k + 1, _ => by dsimp only [unitsPowExpr, exprVarCount]; rw [exprVarCount_unitsPowExpr k]; omega

private theorem macroExprLen_lPubOfExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.wireSaltCtT) :
    macroExprLen fig8SharpOpMacroLDyn (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) ≤
      macroExprLen fig8SharpOpMacroLDyn cV + 1800 := by
  dsimp only [lPubOfExpr, opPure, macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn,
    pureOpLenTight, isCompMFTbl0Op]
  simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem exprOpW_lPubOfExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.wireSaltCtT) :
    exprOpW f8OpW (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) =
      exprOpW f8OpW cV + 7098 := by
  dsimp only [lPubOfExpr, opPure, exprOpW, f8OpW, pureOpWTight]

private theorem exprOpW_sharp_lPubOfExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.wireSaltCtT) :
    exprOpW fig8SharpOpWCap (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) =
      exprOpW fig8SharpOpWCap cV + 7098 := by
  have hb8 : sharpPureOpWCap (.bytesLit 8 (List.replicate 8 0#8)) = 6922 := rfl
  dsimp only [lPubOfExpr, opPure, exprOpW, fig8SharpOpWCap]; rw [hb8]
  dsimp only [sharpPureOpWCap, pureOpWTight]

private theorem exprVarCount_lPubOfExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.wireSaltCtT) :
    exprVarCount (lPubOfExpr ℓ Pt C Dh encPt encT lam cV) = exprVarCount cV + 5 := by
  dsimp only [lPubOfExpr, opPure, exprVarCount]

private theorem macroExprLen_chainGenExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.BV256) :
    macroExprLen fig8SharpOpMacroLDyn (chainGenExpr ℓ Pt C Dh encPt encT lam ck) ≤
      macroExprLen fig8SharpOpMacroLDyn ck + 1500 := by
  have h1 : sessSymTagLenSharp (.hmacSha256Op 1) = 500 := rfl
  dsimp only [chainGenExpr, opSym, opPure, macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn,
    pureOpLenTight, isCompMFTbl0Op]
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem exprOpW_chainGenExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.BV256) :
    exprOpW f8OpW (chainGenExpr ℓ Pt C Dh encPt encT lam ck) =
      exprOpW f8OpW ck + 13844 := by
  dsimp only [chainGenExpr, opSym, opPure, exprOpW, f8OpW, pureOpWTight]

private theorem exprOpW_sharp_chainGenExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.BV256) :
    exprOpW fig8SharpOpWCap (chainGenExpr ℓ Pt C Dh encPt encT lam ck) =
      exprOpW fig8SharpOpWCap ck + 13844 := by
  have hb1 : sharpPureOpWCap (.bytesLit 1 [CryptoGames.Ratchet.chainKeySeed]) = 6922 := rfl
  have hb2 : sharpPureOpWCap (.bytesLit 1 [CryptoGames.Ratchet.messageKeySeed]) = 6922 := rfl
  dsimp only [chainGenExpr, opSym, opPure, exprOpW, fig8SharpOpWCap]; rw [hb1, hb2]

private theorem exprVarCount_chainGenExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (ck : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ReductionDsl.BV256) :
    exprVarCount (chainGenExpr ℓ Pt C Dh encPt encT lam ck) = exprVarCount ck + 2 := by
  dsimp only [chainGenExpr, opSym, opPure, exprVarCount]

private theorem macroExprLen_aeadEncExpr :
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (aeadEncExpr ℓ Pt C Dh encPt encT lam) ≤ 6500 := by
  have hpk := macroExprLen_pkLitExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := [.prod ReductionDsl.BV256 (.prod ReductionDsl.BV256
      (.prod ReductionDsl.BV128 ReductionDsl.U32)),
      .prod ReductionDsl.BV256 (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.PlainT), .prod ReductionDsl.IdKey ReductionDsl.IdKey])
    CryptoGames.Ratchet.LibsignalInst.dummyKey
  dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, macroExprLen, fig8SharpOpMacroLDyn,
    sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, sessSymTagLenSharp, PNat.val_ofNat] at hpk ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem exprOpW_sharp_aeadEncExpr :
    exprOpW (fig8SharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (aeadEncExpr ℓ Pt C Dh encPt encT lam) ≤ 14000 := by
  have hpk := exprOpW_sharp_pkLitExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := [.prod ReductionDsl.BV256 (.prod ReductionDsl.BV256
      (.prod ReductionDsl.BV128 ReductionDsl.U32)),
      .prod ReductionDsl.BV256 (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.PlainT), .prod ReductionDsl.IdKey ReductionDsl.IdKey])
    CryptoGames.Ratchet.LibsignalInst.dummyKey
  dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, exprOpW, fig8SharpOpWCap, sharpPureOpWCap,
    pureOpWTight, AtomicPureOp.cost, PNat.val_ofNat] at hpk ⊢
  omega

private theorem exprVarCount_aeadEncExpr :
    exprVarCount (aeadEncExpr ℓ Pt C Dh encPt encT lam) ≤ 30 := by
  dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, exprVarCount, pkLitExpr]; omega

private theorem macroExprLen_aeadDecExpr :
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (aeadDecExpr ℓ Pt C Dh encPt encT lam) ≤ 10500 := by
  have hpk := macroExprLen_pkLitExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := [.prod ReductionDsl.BV256 (.prod ReductionDsl.BV256
      (.prod ReductionDsl.BV128 ReductionDsl.U32)), ReductionDsl.signalParsedT,
      .prod ReductionDsl.BV256 (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.wireSaltCtT), .prod ReductionDsl.IdKey ReductionDsl.IdKey])
    CryptoGames.Ratchet.LibsignalInst.dummyKey
  have hob := macroExprLen_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := [.prod ReductionDsl.BV256 (.prod ReductionDsl.BV256
      (.prod ReductionDsl.BV128 ReductionDsl.U32)), ReductionDsl.signalParsedT,
      .prod ReductionDsl.BV256 (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.wireSaltCtT), .prod ReductionDsl.IdKey ReductionDsl.IdKey])
    (.snd (.snd (.snd (.var (.succ .zero)))))
    (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
  dsimp only [aeadDecExpr, opSym, opPure, opPtEncPk, macroExprLen, fig8SharpOpMacroLDyn,
    sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, sessSymTagLenSharp, PNat.val_ofNat] at hpk hob ⊢
  simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem exprOpW_sharp_aeadDecExpr :
    exprOpW (fig8SharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (aeadDecExpr ℓ Pt C Dh encPt encT lam) ≤ 22000 := by
  have hb8 : sharpPureOpWCap (.bytesLit 8 (List.replicate 8 0#8)) = 6922 := rfl
  have hpk := exprOpW_sharp_pkLitExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := [.prod ReductionDsl.BV256 (.prod ReductionDsl.BV256
      (.prod ReductionDsl.BV128 ReductionDsl.U32)), ReductionDsl.signalParsedT,
      .prod ReductionDsl.BV256 (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.wireSaltCtT), .prod ReductionDsl.IdKey ReductionDsl.IdKey])
    CryptoGames.Ratchet.LibsignalInst.dummyKey
  have hob := exprOpW_sharp_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := [.prod ReductionDsl.BV256 (.prod ReductionDsl.BV256
      (.prod ReductionDsl.BV128 ReductionDsl.U32)), ReductionDsl.signalParsedT,
      .prod ReductionDsl.BV256 (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.wireSaltCtT), .prod ReductionDsl.IdKey ReductionDsl.IdKey])
    (.snd (.snd (.snd (.var (.succ .zero)))))
    (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
  dsimp only [aeadDecExpr, opSym, opPure, opPtEncPk, exprOpW, fig8SharpOpWCap] at hpk hob ⊢
  rw [hb8]
  dsimp only [sharpPureOpWCap, pureOpWTight, AtomicPureOp.cost, PNat.val_ofNat] at hpk hob ⊢
  omega

private theorem exprVarCount_aeadDecExpr :
    exprVarCount (aeadDecExpr ℓ Pt C Dh encPt encT lam) ≤ 40 := by
  have hob := exprVarCount_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) (Γ := [.prod ReductionDsl.BV256 (.prod ReductionDsl.BV256
      (.prod ReductionDsl.BV128 ReductionDsl.U32)), ReductionDsl.signalParsedT,
      .prod ReductionDsl.BV256 (.prod (.prod (.prod .nat ReductionDsl.fig8HdrT) ReductionDsl.lpubT)
        ReductionDsl.wireSaltCtT), .prod ReductionDsl.IdKey ReductionDsl.IdKey])
    (.snd (.snd (.snd (.var (.succ .zero)))))
    (.snd (.snd (.snd (.snd (.fst (.snd (.var (.succ (.succ .zero)))))))))
  dsimp only [aeadDecExpr, opSym, opPure, opPtEncPk, exprVarCount, pkLitExpr] at hob ⊢; omega

/-- Helper: any `atomicFig8Ops` expression's `liftExprLen` under `f8Tbl` is bounded by
`macroExprLen fig8SharpOpMacroLDyn`. -/
theorem liftExprLen_fig8_le_macro {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e ≤
      macroExprLen fig8SharpOpMacroLDyn e := by
  refine (Computational.Proofs.WordRAM.Session.TightAdviceWeight.liftExprLen_le_macroExprLen
    (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e).trans ?_
  refine Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroExprLen_mono (fun o => ?_) e
  rcases o with (p | (⟨⟩ | o)) | o
  · dsimp only [TightAdviceWeight.liftOpMacroL, f8Tbl, fig8Tbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
      Option.map, Option.isSome, f8OpL, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    split
    · dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · exact le_rfl
  · change 200 + 24 ≤ 224; omega
  · change sessSymTagLenSharp o + 24 ≤ sessSymTagLenSharp o + 24; omega
  · change sessGrpTagLenSharp o + 24 ≤ sessGrpTagLenSharp o + 24; omega

theorem exprOpW_f8_le_sharp (hℓ : ℓ < 10 ^ 6)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    exprOpW f8OpW e ≤ exprOpW fig8SharpOpWCap e := by
  refine exprOpW_mono (fun o => ?_) e
  rcases o with (p | (⟨⟩ | o)) | o
  · exact Computational.Proofs.WordRAM.Session.TightAdviceSharp.pureOpWTight_le_sharp hℓ p
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-! ### Adapter Bounds (`fig8SplitIn`, `fig8AdaptQ/R/QDF/RDF`) -/

private theorem qFree_fig8SplitIn {ιW : Type} {W : OracleSpec ιW} (idOf : Party → IdentityKey) :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) = true := by
  dsimp only [fig8SplitIn, qFree]
  rw [qFree_idKeyLitExpr, qFree_idKeyLitExpr]; rfl

private theorem qFree_fig8AdaptQ {ιW : Type} {W : OracleSpec ιW} :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (fig8AdaptQ ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem qFree_fig8AdaptR {ιW : Type} {W : OracleSpec ιW} :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (fig8AdaptR ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem qFree_fig8AdaptQDF {ιW : Type} {W : OracleSpec ιW} :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem qFree_fig8AdaptRDF {ιW : Type} {W : OracleSpec ιW} :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) = true := rfl

private theorem fig8Adapters_tight_bounds (idOf : Party → IdentityKey) :
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ≤ 430 ∧
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam) ≤ 500 ∧
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptR ℓ Pt C Dh encPt encT lam) ≤ 2000 ∧
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) ≤ 700 ∧
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) ≤ 3000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fig8SplitIn, tightExprLen]
    rw [tightExprLen_idKeyLitExpr, tightExprLen_idKeyLitExpr]; omega
  · dsimp only [fig8AdaptQ, tightExprLen]; omega
  · dsimp only [fig8AdaptR, tightExprLen]; omega
  · dsimp only [fig8AdaptQDF, tightExprLen]; omega
  · dsimp only [fig8AdaptRDF, tightExprLen]; omega

private theorem fig8Adapters_macro_bounds (idOf : Party → IdentityKey) :
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ≤ 530 ∧
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam) ≤ 800 ∧
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptR ℓ Pt C Dh encPt encT lam) ≤ 3000 ∧
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) ≤ 1000 ∧
    macroExprLen (fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) ≤ 4500 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fig8SplitIn, macroExprLen]
    rw [macroExprLen_idKeyLitExpr, macroExprLen_idKeyLitExpr]; omega
  · dsimp only [fig8AdaptQ, macroExprLen]; omega
  · dsimp only [fig8AdaptR, macroExprLen]; omega
  · dsimp only [fig8AdaptQDF, macroExprLen]; omega
  · dsimp only [fig8AdaptRDF, macroExprLen]; omega

private theorem fig8Adapters_opW_litW (idOf : Party → IdentityKey) :
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) = 14020 ∧
    exprOpW (fig8SharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) = 14020 ∧
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptQ ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptR ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))
        (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprLitW (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) = 0 ∧
    exprLitW (fig8AdaptQ ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprLitW (fig8AdaptR ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprLitW (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprLitW (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [fig8SplitIn, exprOpW]
    rw [exprOpW_idKeyLitExpr, exprOpW_idKeyLitExpr]
  · dsimp only [fig8SplitIn, exprOpW]
    rw [exprOpW_sharp_idKeyLitExpr, exprOpW_sharp_idKeyLitExpr]
  · dsimp only [fig8AdaptQ, exprOpW]
  · dsimp only [fig8AdaptR, exprOpW]
  · dsimp only [fig8AdaptQDF, exprOpW]
  · dsimp only [fig8AdaptRDF, exprOpW]
  · dsimp only [fig8SplitIn, idKeyLitExpr, opPure, exprLitW]
  · dsimp only [fig8AdaptQ, exprLitW]
  · dsimp only [fig8AdaptR, exprLitW]
  · dsimp only [fig8AdaptQDF, exprLitW]
  · dsimp only [fig8AdaptRDF, exprLitW]

end AtomicExprBounds

/-! ## §4. `SMOp` `qFree`-Aware Tables & `XS` Single-Session Transfers -/

section SmTransfers

/-- `qFree` indicator on `SMOp`: every op except `.eqCt` is `qFree` under `sessTblL`. -/
@[expose] def smQOp : SMOp → Bool
  | .eqCt => false
  | _ => true

/-- Tight (`qFree`) macro length cap `tightExprLen (smOpMacro o) + 6` for `SMOp`. -/
@[expose] def smTOpL : SMOp → ℕ
  | .eqMsg => 1150
  | .blank => 150
  | _ => 20

/-- Lifted macro length cap `liftExprLen (smOpMacro o)` for `SMOp`. -/
@[expose] def smMOpL : SMOp → ℕ
  | .eqMsg => 1150
  | .eqCt => 2400
  | .blank => 150
  | _ => 20

/-- Wide-bit cap `exprOpW (smOpMacro o)` for `SMOp` (at `ℓ < 10 ^ 6`). -/
@[expose] def smOpW : SMOp → ℕ
  | .eqMsg => 500
  | .eqCt => 500
  | .blank => 65000
  | _ => 0

/-- Sampler length cap for `smSampMacro` / `smDFSampMacro`. -/
@[expose] def smSampL : SMSamp → ℕ
  | .bit => 85
  | _ => 10

/-- Query length cap for `smPureAuxBundle` (`f8ChalTagLen`). -/
@[expose] def smQueryL : CryptoGames.SM.SMTag → ℕ
  | .cr => 1715
  | _ => 1115

/-- Query length cap for `smDFPureAuxBundle` (`dfChalTagLen`). -/
@[expose] def smDFQueryL : CryptoGames.SM.SMTagDF → ℕ
  | .cr => 1715
  | .df => 1265
  | _ => 1115

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem smOpMacro_qFree {ιW : Type} {W : OracleSpec ιW} (o : SMOp) (hq : smQOp o = true) :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (smOpMacro ℓ Pt C Dh encPt encT lam o) = true := by
  cases o with
  | eqCt => exact nomatch hq
  | init | send | receive _ | injOK | stOK | relabelSt | blank => rfl
  | eqMsg =>
      dsimp only [smOpMacro, eqMExpr, opPure, qFree]
      rw [qFree_optBytesEqExpr _ _ rfl rfl]; rfl

private theorem smOpMacro_tightLen (o : SMOp) (hq : smQOp o = true) :
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (smOpMacro ℓ Pt C Dh encPt encT lam o) + 6 ≤ smTOpL o := by
  cases o with
  | eqCt => exact nomatch hq
  | init | send | receive _ | injOK | stOK | relabelSt =>
      dsimp only [smOpMacro, tightExprLen, smTOpL]; omega
  | blank =>
      dsimp only [smOpMacro, smBlankExpr, opPure, tightExprLen, f8OpL, pureOpLenTight,
        isCompMFTbl0Op, smTOpL]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | eqMsg =>
      have hob := tightExprLen_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod (.prod ReductionDsl.lpubT ReductionDsl.PlainT)
          (.prod ReductionDsl.lpubT ReductionDsl.PlainT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.fst (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.snd (.var .zero))))))
      dsimp only [smOpMacro, eqMExpr, opPure, tightExprLen, f8OpL, pureOpLenTight,
        isCompMFTbl0Op, smTOpL] at hob ⊢
      simp only [↓reduceIte]; omega

private theorem smOpMacro_liftLen {ιW : Type} {W : OracleSpec ιW} (o : SMOp) :
    liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W))
      (smOpMacro ℓ Pt C Dh encPt encT lam o) ≤ smMOpL o := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt =>
      rw [liftExprLen_of_qFree _ _ _ _ rfl]
      dsimp only [smOpMacro, tightExprLen, smMOpL]; omega
  | blank =>
      rw [liftExprLen_of_qFree _ _ _ _ rfl]
      have h := smOpMacro_tightLen (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) .blank rfl
      dsimp only [smTOpL, smMOpL] at h ⊢; omega
  | eqMsg =>
      rw [liftExprLen_of_qFree _ _ _ _ (smOpMacro_qFree (W := W) .eqMsg rfl)]
      have h := smOpMacro_tightLen (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) .eqMsg rfl
      dsimp only [smTOpL, smMOpL] at h ⊢; omega
  | eqCt =>
      refine (liftExprLen_fig8_le_macro (W := W) _).trans ?_
      have hlct := macroExprLen_lctEqBody (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fig8CtT ReductionDsl.fig8CtT,
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))
      dsimp only [smOpMacro, smEqCtExpr, optPtEqExpr, opGrp, macroExprLen, fig8SharpOpMacroLDyn,
        sessGrpTagLenSharp, smMOpL] at hlct ⊢
      rw [macroExprLen_renameM]
      dsimp only [macroExprLen]; omega

private theorem smOpMacro_opW (hℓ : ℓ < 10 ^ 6) (o : SMOp) :
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (smOpMacro ℓ Pt C Dh encPt encT lam o) ≤ smOpW o := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt => exact le_rfl
  | blank =>
      dsimp only [smOpMacro, smBlankExpr, opPure, exprOpW, f8OpW, pureOpWTight,
        AtomicPureOp.cost, smOpW]; omega
  | eqMsg =>
      have hob := exprOpW_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod (.prod ReductionDsl.lpubT ReductionDsl.PlainT)
          (.prod ReductionDsl.lpubT ReductionDsl.PlainT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.fst (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.snd (.var .zero))))))
      dsimp only [smOpMacro, eqMExpr, opPure, exprOpW, f8OpW, pureOpWTight, smOpW] at hob ⊢
      omega
  | eqCt =>
      have hlct := exprOpW_lctEqBody (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fig8CtT ReductionDsl.fig8CtT,
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))
      dsimp only [smOpMacro, smEqCtExpr, optPtEqExpr, opGrp, exprOpW, f8OpW, smOpW] at hlct ⊢
      rw [exprOpW_renameM]
      dsimp only [exprOpW]; omega

private theorem smOpMacro_litW (o : SMOp) :
    exprLitW (smOpMacro ℓ Pt C Dh encPt encT lam o) = 0 := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt | blank => rfl
  | eqMsg =>
      dsimp only [smOpMacro, eqMExpr, optBytesEqExpr, opPure, exprLitW]
      rw [exprLitW_renameM]; rfl
  | eqCt =>
      dsimp only [smOpMacro, smEqCtExpr, optPtEqExpr, lctEqBody, opPure, opGrp, exprLitW]
      rw [exprLitW_renameM]; rfl

/-- Query length function for `f8Tbl` + `ptStbl` + challenge oracle `chalLen`. -/
@[expose] def f8WithChalLen {ιW : Type} {W : OracleSpec ιW} [SampleableType Pt]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (ptStbl ℓ Pt W I)).Tag → ℕ
  | .inl g₁ => f8OpQL (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) g₁
  | .inr (.inl _) => 200
  | .inr (.inr g) => chalLen g

theorem liftCompLen_fig8ToSessOps [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
        (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
          (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)) =
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (f8Tbl (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (ptStbl ℓ Pt W I) f8OpL 75
        (f8WithChalLen (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) I chalLen) c := by
  let tblMid : OpQTbl (Ops.sum (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)))
      (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
    Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum
      (f8Tbl (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum
        (Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl ℓ Pt
          (TEmbed.primL (sessPrimSpec ℓ Pt) W) decT)
        (Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl ℓ Pt
          (TEmbed.primL (sessPrimSpec ℓ Pt) W) decT encT))
  let qMid : (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tblMid
      (ptStbl ℓ Pt W I)).Tag → ℕ := fun g =>
    match g with
    | .inl g₁ => sessBaseTagLenSharp (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) chalLen
        (.inl ⟨.inl g₁.1, by
          dsimp only [sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
            Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum]
          rw [Option.isSome_map]; exact g₁.2⟩)
    | .inr (.inl _) => 200
    | .inr (.inr g) => chalLen g
  let qF8 := f8WithChalLen (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) I chalLen
  have h1 := liftCompLen_inlOpsC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    tblMid (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    (fun o => by
      dsimp only [sessTblL, tblMid, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum]
      exact Option.isSome_map)
    sessOpLenTight 75 qMid
    (sessBaseTagLenSharp (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) chalLen)
    (fun _ _ _ => rfl)
    (fun g => by rcases g with _ | _ <;> rfl)
    (inlOpsC c)
  have h2 := liftCompLen_inlOpsC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (f8Tbl (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
    tblMid (ptStbl ℓ Pt W I)
    (fun o => by
      dsimp only [tblMid, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum]
      exact Option.isSome_map)
    (fun o => sessOpLenTight (K := K) (decT := decT) (.inl o)) 75 qF8 qMid
    (fun o h₁ h₂ => by
      rcases o with (p | (⟨⟩ | o)) | o
      · exact nomatch h₁
      · rfl
      · rfl
      · rfl)
    (fun g => by rcases g with _ | _ <;> rfl)
    c
  have hOp : (fun o => sessOpLenTight (K := K) (decT := decT) (.inl (.inl o))) =
      f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
    funext o; rcases o with (p | (_ | _)) | _ <;> rfl
  rw [h1, h2, hOp]

/-- **Sharp `XS` transfer for `dynFig8SingleRed (compileSmAtomic ... R₀)`** (`challSim`, `privRedB`).
Outputs exact `(liftCompLen, compOpW, compLitW)` bounds directly from shallow `R₀`. -/
theorem dynFig8SingleRed_compileSmAtomic_tight [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey)
    (R₀ : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (smIface Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (smCodec Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool) :
    let R_stat := compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R₀
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    let RL := Computational.Proofs.WordRAM.Session.Fig8Compile.liftSessBaseRed
      ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) RS
    (liftCompLen (withAtomicSmp (fig8SmIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
        (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp f8ChalTagLen) RS.init +
      liftCompLen (withAtomicSmp (fig8SmIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
        (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp f8ChalTagLen) RS.handle +
      liftCompLen (withAtomicSmp (fig8SmIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
        (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp f8ChalTagLen) RS.finish ≤
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R₀.init +
        qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R₀.handle +
        qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R₀.finish + 3600) ∧
    (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤
      compOpW smOpW R₀.init + compOpW smOpW R₀.handle + compOpW smOpW R₀.finish + 15000) ∧
    (compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish)) := by
  intro R_stat RS RL
  have hQFL : ∀ {Γ t} (c : Comp (fig8SmOpsShallow ℓ Pt) _ Γ t),
      liftCompLen (withAtomicSmp (fig8SmIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
        (f8Tbl (W := Fig8G Pt ℓ))
        (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
        f8OpL 75
        (f8WithChalLen (W := Fig8G Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fig8SmIface ℓ Pt) f8ChalTagLen)
        (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) c) ≤
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL c := by
    intro Γ t c
    exact liftCompLen_compilePureAuxComp_le_qf (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      _ _ _ _ _ _ smQOp smTOpL smMOpL smSampL smQueryL
      (fun o hq => smOpMacro_qFree (W := Fig8G Pt ℓ) o hq)
      (fun o hq => smOpMacro_tightLen o hq)
      (fun o => smOpMacro_liftLen (W := Fig8G Pt ℓ) o)
      (fun s => by
        cases s with
        | bit =>
            dsimp only [smPureAuxBundle, smSampMacro, liftCompLen, liftExprLen, ptStbl, Option.isSome, qFree,
              tightExprLen, smSampL]
            simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega
        | key | coins | rcoins =>
            dsimp only [smPureAuxBundle, smSampMacro, liftCompLen, liftExprLen, qFree,
              tightExprLen, smSampL]
            simp only [↓reduceIte]; omega)
      (fun g => by
        cases g <;>
          (dsimp only [smPureAuxBundle, liftCompLen, liftExprLen, qFree, tightExprLen,
            f8WithChalLen, f8ChalTagLen, smQueryL]
           simp only [↓reduceIte]; omega))
      c
  have hQFW : ∀ {Γ t} (c : Comp (fig8SmOpsShallow ℓ Pt) _ Γ t),
      compOpW f8OpW (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) c) ≤
      compOpW smOpW c :=
    compOpW_compilePureAuxComp_le (smPureAuxBundle ℓ Pt C Dh encPt encT lam) f8OpW smOpW
      (smOpMacro_opW hℓ)
      (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
  have hQFLit : ∀ {Γ t} (c : Comp (fig8SmOpsShallow ℓ Pt) _ Γ t),
      compLitW (compilePureAuxComp (smPureAuxBundle ℓ Pt C Dh encPt encT lam) c) = compLitW c :=
    compLitW_compilePureAuxComp_eq (smPureAuxBundle ℓ Pt C Dh encPt encT lam) smOpMacro_litW
      (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
  obtain ⟨hTSp, hTAQ, hTAR, _, _⟩ := fig8Adapters_tight_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨hWSp, _, hWAQ, hWAR, _, _, hLitSp, hLitAQ, hLitAR, _, _⟩ :=
    fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) idOf
  have hRstat : R_stat = compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [R_stat, compileSmAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  have hQFI := hQFL R₀.init
  have hQFH := hQFL R₀.handle
  have hQFF := hQFL R₀.finish
  have hWI := hQFW R₀.init
  have hWH := hQFW R₀.handle
  have hWF := hQFW R₀.finish
  have hLitI := hQFLit R₀.init
  have hLitH := hQFLit R₀.handle
  have hLitF := hQFLit R₀.finish
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [RS, fig8ToSessOps, dynFig8SingleRed, mkInitOnlyDynRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [liftCompLen_fig8ToSessOps (W := Fig8G Pt ℓ) (K := K) (decT := decT) (fig8SmIface ℓ Pt) f8ChalTagLen,
      liftCompLen_fig8ToSessOps (W := Fig8G Pt ℓ) (K := K) (decT := decT) (fig8SmIface ℓ Pt) f8ChalTagLen,
      liftCompLen_fig8ToSessOps (W := Fig8G Pt ℓ) (K := K) (decT := decT) (fig8SmIface ℓ Pt) f8ChalTagLen]
    have hD := liftCompLen_dynPureAuxInit_le (withAtomicSmp (fig8SmIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ))
      (f8Tbl (W := Fig8G Pt ℓ))
      (ptStbl ℓ Pt (Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
      f8OpL 75
      (f8WithChalLen (W := Fig8G Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fig8SmIface ℓ Pt) f8ChalTagLen)
      R_stat.init
    rw [hRstat] at hD ⊢
    dsimp only [compilePureAuxRed, smToFig8Adapters, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
      callAdaptR, liftCompLen] at hD ⊢
    rw [liftCompLen_renameM] at hD
    rw [liftCompLen_renameM, liftCompLen_renameM]
    rw [liftExprLen_of_qFree _ _ _ _ (qFree_fig8SplitIn (W := Fig8G Pt ℓ) idOf)] at hD
    simp only [liftExprLen, qFree, qFree_renameM, qFree_fig8AdaptQ, qFree_fig8AdaptR,
      Bool.and_self, tightExprLen, ↓reduceIte, tightExprLen_renameM] at hD ⊢
    omega
  · dsimp only [RS, fig8ToSessOps, dynFig8SingleRed, mkInitOnlyDynRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
      compOpW_inlOpsC, compOpW_inlOpsC]
    have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
        f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
      funext o; rcases o with (p | (_ | _)) | _ <;> rfl
    rw [hopW]
    have hD := compOpW_dynPureAuxInit_le' f8OpW R_stat.init
    rw [hRstat] at hD ⊢
    dsimp only [compilePureAuxRed, smToFig8Adapters, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
      callAdaptR, compOpW, exprOpW] at hD ⊢
    simp only [compOpW_renameM, exprOpW_renameM, exprOpW] at hD ⊢
    omega
  · refine (dynFig8SingleRed_litW_le (K := K) (decT := decT) (W := Fig8G Pt ℓ)
      (I := fig8SmIface ℓ Pt) R_stat).trans ?_
    rw [hRstat]
    dsimp only [compilePureAuxRed, smToFig8Adapters, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
      callAdaptR, compLitW, exprLitW]
    simp only [compLitW_renameM', exprLitW_renameM, exprLitW]
    omega

/-- **Sharp `XS` transfer for `dynFig8SingleRed (compileSmDFAtomic ... R₀)`** (`challSimDF`). -/
theorem dynFig8SingleRed_compileSmDFAtomic_tight [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey)
    (R₀ : CostedReduction (fig8SmOpsShallow ℓ Pt)
      (smIfaceDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (smCodecDF Unit (Fig8St Pt) Unit (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) Unit (Fig8C Pt))
      .unit .unit .bool .bool) :
    let R_stat := compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R₀
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    let RL := Computational.Proofs.WordRAM.Session.Fig8Compile.liftSessBaseRed
      ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) RS
    (liftCompLen (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp dfChalTagLen) RS.init +
      liftCompLen (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp dfChalTagLen) RS.handle +
      liftCompLen (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp dfChalTagLen) RS.finish ≤
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R₀.init +
        qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R₀.handle +
        qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R₀.finish + 4800) ∧
    (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤
      compOpW smOpW R₀.init + compOpW smOpW R₀.handle + compOpW smOpW R₀.finish + 15000) ∧
    (compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish)) := by
  intro R_stat RS RL
  have hQFL : ∀ {Γ t} (c : Comp (fig8SmOpsShallow ℓ Pt) _ Γ t),
      liftCompLen (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
        (f8Tbl (W := Fig8DFG Pt ℓ))
        (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
        f8OpL 75
        (f8WithChalLen (W := Fig8DFG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fig8SmIfaceDF ℓ Pt) dfChalTagLen)
        (compilePureAuxComp (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) c) ≤
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL c := by
    intro Γ t c
    exact liftCompLen_compilePureAuxComp_le_qf (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      _ _ _ _ _ _ smQOp smTOpL smMOpL smSampL smDFQueryL
      (fun o hq => smOpMacro_qFree (W := Fig8DFG Pt ℓ) o hq)
      (fun o hq => smOpMacro_tightLen o hq)
      (fun o => smOpMacro_liftLen (W := Fig8DFG Pt ℓ) o)
      (fun s => by
        cases s with
        | bit =>
            dsimp only [smDFPureAuxBundle, smDFSampMacro, liftCompLen, liftExprLen, ptStbl, Option.isSome, qFree,
              tightExprLen, smSampL]
            simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega
        | key | coins | rcoins =>
            dsimp only [smDFPureAuxBundle, smDFSampMacro, liftCompLen, liftExprLen, qFree,
              tightExprLen, smSampL]
            simp only [↓reduceIte]; omega)
      (fun g => by
        cases g <;>
          (dsimp only [smDFPureAuxBundle, liftCompLen, liftExprLen, qFree, tightExprLen,
            f8WithChalLen, dfChalTagLen, smDFQueryL]
           simp only [↓reduceIte]; omega))
      c
  have hQFW : ∀ {Γ t} (c : Comp (fig8SmOpsShallow ℓ Pt) _ Γ t),
      compOpW f8OpW (compilePureAuxComp (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) c) ≤
      compOpW smOpW c :=
    compOpW_compilePureAuxComp_le (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) f8OpW smOpW
      (smOpMacro_opW hℓ)
      (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
  have hQFLit : ∀ {Γ t} (c : Comp (fig8SmOpsShallow ℓ Pt) _ Γ t),
      compLitW (compilePureAuxComp (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) c) = compLitW c :=
    compLitW_compilePureAuxComp_eq (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) smOpMacro_litW
      (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
  obtain ⟨hTSp, _, _, hTAQ, hTAR⟩ := fig8Adapters_tight_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨hWSp, _, _, _, hWAQ, hWAR, hLitSp, _, _, hLitAQ, hLitAR⟩ :=
    fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) idOf
  have hRstat : R_stat = compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (smDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [R_stat, compileSmDFAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  have hQFI := hQFL R₀.init
  have hQFH := hQFL R₀.handle
  have hQFF := hQFL R₀.finish
  have hWI := hQFW R₀.init
  have hWH := hQFW R₀.handle
  have hWF := hQFW R₀.finish
  have hLitI := hQFLit R₀.init
  have hLitH := hQFLit R₀.handle
  have hLitF := hQFLit R₀.finish
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [RS, fig8ToSessOps, dynFig8SingleRed, mkInitOnlyDynRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [liftCompLen_fig8ToSessOps (W := Fig8DFG Pt ℓ) (K := K) (decT := decT) (fig8SmIfaceDF ℓ Pt) dfChalTagLen,
      liftCompLen_fig8ToSessOps (W := Fig8DFG Pt ℓ) (K := K) (decT := decT) (fig8SmIfaceDF ℓ Pt) dfChalTagLen,
      liftCompLen_fig8ToSessOps (W := Fig8DFG Pt ℓ) (K := K) (decT := decT) (fig8SmIfaceDF ℓ Pt) dfChalTagLen]
    have hD := liftCompLen_dynPureAuxInit_le (withAtomicSmp (fig8SmIfaceDF ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ))
      (f8Tbl (W := Fig8DFG Pt ℓ))
      (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))
      f8OpL 75
      (f8WithChalLen (W := Fig8DFG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fig8SmIfaceDF ℓ Pt) dfChalTagLen)
      R_stat.init
    rw [hRstat] at hD ⊢
    dsimp only [compilePureAuxRed, smDFToFig8Adapters, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
      callAdaptR, liftCompLen] at hD ⊢
    rw [liftCompLen_renameM] at hD
    rw [liftCompLen_renameM, liftCompLen_renameM]
    rw [liftExprLen_of_qFree _ _ _ _ (qFree_fig8SplitIn (W := Fig8DFG Pt ℓ) idOf)] at hD
    simp only [liftExprLen, qFree, qFree_renameM, qFree_fig8AdaptQDF, qFree_fig8AdaptRDF,
      Bool.and_self, tightExprLen, ↓reduceIte, tightExprLen_renameM] at hD ⊢
    omega
  · dsimp only [RS, fig8ToSessOps, dynFig8SingleRed, mkInitOnlyDynRed,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
    rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC,
      compOpW_inlOpsC, compOpW_inlOpsC]
    have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
        f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
      funext o; rcases o with (p | (_ | _)) | _ <;> rfl
    rw [hopW]
    have hD := compOpW_dynPureAuxInit_le' f8OpW R_stat.init
    rw [hRstat] at hD ⊢
    dsimp only [compilePureAuxRed, smDFToFig8Adapters, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
      callAdaptR, compOpW, exprOpW] at hD ⊢
    simp only [compOpW_renameM, exprOpW_renameM, exprOpW] at hD ⊢
    omega
  · refine (dynFig8SingleRed_litW_le (K := K) (decT := decT) (W := Fig8DFG Pt ℓ)
      (I := fig8SmIfaceDF ℓ Pt) R_stat).trans ?_
    rw [hRstat]
    dsimp only [compilePureAuxRed, smDFToFig8Adapters, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
      callAdaptR, compLitW, exprLitW]
    simp only [compLitW_renameM', exprLitW_renameM, exprLitW]
    omega

end SmTransfers

/-! ## §5. `CKAOp` Sharp Weights & `M1` Single-Session Transfers (`cka`/`prng`/`fs`) -/

section CkaTransfers

/-- Per-operator macro length cap `macroExprLen fig8SharpOpMacroLDyn (ckaOpMacro B0 o) + 6`. -/
@[expose] def ckaOpL : CKAOp → ℕ
  | .ckaInitA => 1200
  | .ckaInitB => 40
  | .ckaSend => 2600
  | .ckaReceive => 1300
  | .prngInit => 20
  | .prngUp => 1400
  | .fsInitSender => 100
  | .fsInitReceiver => 150
  | .fsSend => 9500
  | .fsReceive _ => 21000
  | .eqT => 600
  | .eqI => 600
  | .eqM => 2000
  | .eqE => 1300
  | .lamI => 600
  | .defaultE => 500

/-- Per-operator wide-bit cap `exprOpW fig8SharpOpWCap (ckaOpMacro B0 o)` (independent of `B0`). -/
@[expose] def ckaOpW : CKAOp → ℕ
  | .ckaInitA | .ckaInitB | .ckaSend | .ckaReceive | .prngInit | .prngUp
  | .fsInitSender | .fsInitReceiver | .eqT | .eqI | .lamI => 0
  | .fsSend => 29000
  | .fsReceive _ => 60000
  | .eqM => 500
  | .eqE => 300
  | .defaultE => 10500

/-- Per-sampler macro length cap for `ckaSampMacro`/`prngSampMacro`/`fsSampMacro`. -/
@[expose] def ckaSampL : CKASamp → ℕ
  | .i => 230
  | _ => 105

/-- `qFree` indicator on `CKAOp` (for multi-FS router reductions). -/
@[expose] def ckaQOp : CKAOp → Bool
  | .ckaInitB | .prngInit | .fsInitSender | .fsInitReceiver | .eqM | .eqE | .defaultE => true
  | _ => false

/-- Tight (`qFree`) length cap `tightExprLen f8OpL (ckaOpMacro B0 o) + 6` for `qFree` `CKAOp`s. -/
@[expose] def ckaTOpL : CKAOp → ℕ
  | .ckaInitB => 30
  | .prngInit => 16
  | .fsInitSender => 40
  | .fsInitReceiver => 70
  | .eqM => 1150
  | .eqE => 700
  | .defaultE => 400
  | o => ckaOpL o

/-- Variable-count cap `exprVarCount (ckaOpMacro B0 o)` (for `substQueryComp` on multi-FS reds). -/
@[expose] def ckaVarC : CKAOp → ℕ
  | .ckaInitA | .ckaInitB | .prngInit | .prngUp | .fsInitSender | .fsInitReceiver
  | .eqT | .eqI => 1
  | .ckaSend => 9
  | .ckaReceive => 5
  | .fsSend => 50
  | .fsReceive _ => 130
  | .eqM => 20
  | .eqE => 8
  | .lamI | .defaultE => 0

/-- Shorthand `eWeight` for shallow `fig8CkaOpsShallow` expressions. -/
@[expose, reducible] def ckaEW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}
    {Γ : List (Ty _)} {t : Ty _}
    (e : Expr (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) Γ t) : ℕ :=
  eWeight ckaOpL ckaOpW e

/-- Shorthand `cWeight` for shallow `fig8CkaOpsShallow` computations (`qW = fun _ => 1150`). -/
@[expose, reducible] def ckaCW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}
    {ι : Type} {T : OracleSpec ι}
    {I : Iface _ T} {Γ : List (Ty _)} {t : Ty _}
    (sL : I.smp.Samp → ℕ) (qL : I.Tag → ℕ)
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I Γ t) : ℕ :=
  cWeight ckaOpL ckaOpW sL qL c

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

theorem ckaOpMacro_macroLen (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    macroExprLen fig8SharpOpMacroLDyn (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) + 6 ≤
      ckaOpL o := by
  cases o with
  | ckaInitA =>
      dsimp only [ckaOpMacro, ckaInitAExpr, opGrp, macroExprLen, fig8SharpOpMacroLDyn,
        sessGrpTagLenSharp, ckaOpL]; omega
  | ckaInitB | prngInit | fsInitSender | fsInitReceiver =>
      dsimp only [ckaOpMacro, ckaInitBExpr, prngInitExpr, fsInitSendExpr, fsInitRecvExpr,
        macroExprLen, ckaOpL]; omega
  | ckaSend =>
      dsimp only [ckaOpMacro, ckaSendExpr, opGrp, macroExprLen, fig8SharpOpMacroLDyn,
        sessGrpTagLenSharp, ckaOpL]; omega
  | ckaReceive =>
      dsimp only [ckaOpMacro, ckaRecvExpr, opGrp, macroExprLen, fig8SharpOpMacroLDyn,
        sessGrpTagLenSharp, ckaOpL]; omega
  | prngUp =>
      dsimp only [ckaOpMacro, prngUpExpr, opGrp, macroExprLen, fig8SharpOpMacroLDyn,
        sessGrpTagLenSharp, ckaOpL]; omega
  | eqT | eqI =>
      dsimp only [ckaOpMacro, eqPtExpr, opGrp, macroExprLen, fig8SharpOpMacroLDyn,
        sessGrpTagLenSharp, ckaOpL]; omega
  | lamI =>
      dsimp only [ckaOpMacro, lamIExpr, opGrp, macroExprLen, fig8SharpOpMacroLDyn,
        sessGrpTagLenSharp, ckaOpL]; omega
  | defaultE =>
      dsimp only [ckaOpMacro, defaultEExpr, opPure, macroExprLen, fig8SharpOpMacroLDyn,
        sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, ckaOpL]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | eqM =>
      have hob := macroExprLen_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod (.prod ReductionDsl.lpubT ReductionDsl.PlainT)
          (.prod ReductionDsl.lpubT ReductionDsl.PlainT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.fst (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.snd (.var .zero))))))
      dsimp only [ckaOpMacro, eqMExpr, opPure, macroExprLen, fig8SharpOpMacroLDyn,
        sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, ckaOpL] at hob ⊢
      simp only [↓reduceIte]; omega
  | eqE =>
      have hlct := macroExprLen_lctEqBody (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.lctT ReductionDsl.lctT,
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var .zero)) (.snd (.var .zero))
      dsimp only [ckaOpMacro, eqEExpr, macroExprLen, ckaOpL] at hlct ⊢; omega
  | fsSend =>
      have hcg := macroExprLen_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fsSendStT (.prod ReductionDsl.fig8HdrT
            (.prod ReductionDsl.lpubT ReductionDsl.PlainT)),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.fst (.var .zero)))
      have hae := macroExprLen_aeadEncExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
      dsimp only [ckaOpMacro, fsSendExpr, appAux, macroExprLen, ckaOpL] at hcg ⊢
      rw [macroExprLen_renameM]; omega
  | fsReceive B =>
      have hlp := macroExprLen_lPubOfExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.var .zero))))
      have hcg1 := macroExprLen_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.unit, ReductionDsl.fsRecvStT, ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var (.succ .zero)))
      have hcg2 := macroExprLen_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [ReductionDsl.fsRecvStT, ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var .zero))
      have hup := macroExprLen_unitsPowExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) 15
        (Γ := [ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
      have had := macroExprLen_aeadDecExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
      dsimp only [ckaOpMacro, fsRecvExpr, appAux, macroExprLen, ckaOpL] at hlp hcg1 hcg2 hup ⊢
      rw [macroExprLen_renameM]; omega

theorem ckaOpMacro_opW_sharp (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    exprOpW fig8SharpOpWCap (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaOpW o := by
  cases o with
  | ckaInitA | ckaInitB | ckaSend | ckaReceive | prngInit | prngUp
  | fsInitSender | fsInitReceiver | eqT | eqI | lamI =>
      dsimp only [ckaOpMacro, ckaInitAExpr, ckaInitBExpr, ckaSendExpr, ckaRecvExpr, prngInitExpr,
        prngUpExpr, fsInitSendExpr, fsInitRecvExpr, eqPtExpr, lamIExpr, opGrp, exprOpW,
        fig8SharpOpWCap, ckaOpW]; omega
  | defaultE =>
      have hb32 : sharpPureOpWCap (.bytesLit 32 []) = 6922 := rfl
      dsimp only [ckaOpMacro, defaultEExpr, opPure, exprOpW, fig8SharpOpWCap]
      rw [hb32]
      dsimp only [sharpPureOpWCap, pureOpWTight, ckaOpW]; omega
  | eqM =>
      have hob := exprOpW_sharp_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod (.prod ReductionDsl.lpubT ReductionDsl.PlainT)
          (.prod ReductionDsl.lpubT ReductionDsl.PlainT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.fst (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.snd (.var .zero))))))
      dsimp only [ckaOpMacro, eqMExpr, opPure, exprOpW, fig8SharpOpWCap, sharpPureOpWCap,
        pureOpWTight, ckaOpW] at hob ⊢; omega
  | eqE =>
      have hlct := exprOpW_sharp_lctEqBody (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.lctT ReductionDsl.lctT,
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var .zero)) (.snd (.var .zero))
      dsimp only [ckaOpMacro, eqEExpr, exprOpW, ckaOpW] at hlct ⊢; omega
  | fsSend =>
      have hcg := exprOpW_sharp_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fsSendStT (.prod ReductionDsl.fig8HdrT
            (.prod ReductionDsl.lpubT ReductionDsl.PlainT)),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.fst (.var .zero)))
      have hae := exprOpW_sharp_aeadEncExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
      dsimp only [ckaOpMacro, fsSendExpr, appAux, exprOpW, ckaOpW] at hcg ⊢
      rw [exprOpW_renameM]; omega
  | fsReceive B =>
      have hlp := exprOpW_sharp_lPubOfExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.var .zero))))
      have hcg1 := exprOpW_sharp_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.unit, ReductionDsl.fsRecvStT, ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var (.succ .zero)))
      have hcg2 := exprOpW_sharp_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [ReductionDsl.fsRecvStT, ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var .zero))
      have hup := exprOpW_sharp_unitsPowExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) 15
        (Γ := [ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
      have had := exprOpW_sharp_aeadDecExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
      dsimp only [ckaOpMacro, fsRecvExpr, appAux, exprOpW, ckaOpW] at hlp hcg1 hcg2 hup ⊢
      rw [exprOpW_renameM]; omega

theorem ckaOpMacro_qFree {ιW : Type} {W : OracleSpec ιW} (idOf : Party → IdentityKey) (B0 : ℕ)
    (o : CKAOp) (hq : ckaQOp o = true) :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) = true := by
  cases o with
  | ckaInitB | prngInit | fsInitSender | fsInitReceiver | defaultE => rfl
  | eqM =>
      dsimp only [ckaOpMacro, eqMExpr, opPure, qFree]
      rw [qFree_optBytesEqExpr _ _ rfl rfl]; rfl
  | eqE => exact qFree_lctEqBody _ _ rfl rfl
  | ckaInitA | ckaSend | ckaReceive | prngUp | fsSend | fsReceive _ | eqT | eqI | lamI =>
      exact nomatch hq

theorem ckaOpMacro_tightLen (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp)
    (hq : ckaQOp o = true) :
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) + 6 ≤ ckaTOpL o := by
  cases o with
  | ckaInitB | prngInit | fsInitSender | fsInitReceiver =>
      dsimp only [ckaOpMacro, ckaInitBExpr, prngInitExpr, fsInitSendExpr, fsInitRecvExpr,
        tightExprLen, ckaTOpL]; omega
  | defaultE =>
      dsimp only [ckaOpMacro, defaultEExpr, opPure, tightExprLen, f8OpL,
        pureOpLenTight, isCompMFTbl0Op, ckaTOpL]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | eqM =>
      have hob := tightExprLen_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod (.prod ReductionDsl.lpubT ReductionDsl.PlainT)
          (.prod ReductionDsl.lpubT ReductionDsl.PlainT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.fst (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.snd (.var .zero))))))
      dsimp only [ckaOpMacro, eqMExpr, opPure, tightExprLen, f8OpL, pureOpLenTight,
        isCompMFTbl0Op, ckaTOpL] at hob ⊢
      simp only [↓reduceIte]; omega
  | eqE =>
      have hlct := tightExprLen_lctEqBody (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.lctT ReductionDsl.lctT,
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var .zero)) (.snd (.var .zero))
      dsimp only [ckaOpMacro, eqEExpr, tightExprLen, ckaTOpL] at hlct ⊢; omega
  | ckaInitA | ckaSend | ckaReceive | prngUp | fsSend | fsReceive _ | eqT | eqI | lamI =>
      exact nomatch hq

theorem ckaOpMacro_liftLen {ιW : Type} {W : OracleSpec ιW}
    (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaOpL o :=
  (liftExprLen_fig8_le_macro (W := W) _).trans
    (Nat.le_of_succ_le (Nat.le_trans (Nat.le_add_right _ 5) (ckaOpMacro_macroLen idOf B0 o)))

theorem ckaOpMacro_opW (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaOpW o :=
  (exprOpW_f8_le_sharp hℓ _).trans (ckaOpMacro_opW_sharp idOf B0 o)

theorem ckaOpMacro_varCount (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    exprVarCount (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaVarC o := by
  cases o with
  | ckaInitA | ckaInitB | prngInit | prngUp | fsInitSender | fsInitReceiver | eqT | eqI | lamI
  | defaultE | ckaSend | ckaReceive =>
      dsimp only [ckaOpMacro, ckaInitAExpr, ckaInitBExpr, ckaSendExpr, ckaRecvExpr, prngInitExpr,
        prngUpExpr, fsInitSendExpr, fsInitRecvExpr, eqPtExpr, lamIExpr, defaultEExpr, opGrp,
        opPure, exprVarCount, ckaVarC]; omega
  | eqM =>
      have hob := exprVarCount_optBytesEqExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod (.prod ReductionDsl.lpubT ReductionDsl.PlainT)
          (.prod ReductionDsl.lpubT ReductionDsl.PlainT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.fst (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.snd (.var .zero))))))
      dsimp only [ckaOpMacro, eqMExpr, opPure, exprVarCount, ckaVarC] at hob ⊢; omega
  | eqE =>
      have hlct := exprVarCount_lctEqBody (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.lctT ReductionDsl.lctT,
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var .zero)) (.snd (.var .zero))
      dsimp only [ckaOpMacro, eqEExpr, exprVarCount, ckaVarC] at hlct ⊢; omega
  | fsSend =>
      have hcg := exprVarCount_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fsSendStT (.prod ReductionDsl.fig8HdrT
            (.prod ReductionDsl.lpubT ReductionDsl.PlainT)),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.fst (.var .zero)))
      have hae := exprVarCount_aeadEncExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
      dsimp only [ckaOpMacro, fsSendExpr, appAux, exprVarCount, ckaVarC] at hcg ⊢
      rw [exprVarCount_renameM]; omega
  | fsReceive B =>
      have hlp := exprVarCount_lPubOfExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.snd (.snd (.snd (.var .zero))))
      have hcg1 := exprVarCount_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [.unit, ReductionDsl.fsRecvStT, ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var (.succ .zero)))
      have hcg2 := exprVarCount_chainGenExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
        (Γ := [ReductionDsl.fsRecvStT, ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
        (.fst (.var .zero))
      have hup := exprVarCount_unitsPowExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) 15
        (Γ := [ReductionDsl.lpubT,
          .prod ReductionDsl.fsRecvStT (.prod ReductionDsl.fig8HdrT ReductionDsl.lctT),
          .prod ReductionDsl.IdKey ReductionDsl.IdKey])
      have had := exprVarCount_aeadDecExpr (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)
      dsimp only [ckaOpMacro, fsRecvExpr, appAux, exprVarCount, ckaVarC] at hlp hcg1 hcg2 hup ⊢
      rw [exprVarCount_renameM]; omega

/-- Generic helper: `fig8CW` of a `compilePureAuxRed` with `fig8SplitIn` and `fig8AdaptQ/R` (or
`QDF/RDF`) is bounded by `ckaCW` of the shallow reduction plus `3,000,000`. -/
private theorem fig8CW_compilePureAuxRed_cka_le [SampleableType Pt]
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
    {I₁ : Iface _ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (idOf : Party → IdentityKey) (B0 : ℕ)
    (M : PureAuxBundle _ (atomicSig ℓ Pt)
      (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ I₂ (.prod ReductionDsl.IdKey ReductionDsl.IdKey))
    (A : PureAuxAdapters M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂
      (.prod ReductionDsl.IdKey ReductionDsl.IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (sL₂ : I₂.smp.Samp → ℕ) (qL₂ : I₂.Tag → ℕ) (sL₁ : I₁.smp.Samp → ℕ) (qL₁ : I₁.Tag → ℕ)
    (hOpL : ∀ o, macroExprLen fig8SharpOpMacroLDyn (M.opMacro o) + 6 ≤ ckaOpL o)
    (hOpW : ∀ o, exprOpW fig8SharpOpWCap (M.opMacro o) ≤ ckaOpW o)
    (hSL : ∀ s, macroCompLen fig8SharpOpMacroLDyn sL₂ qL₂ (M.sampMacro s) + 6 ≤ sL₁ s)
    (hSW : ∀ s, compOpW fig8SharpOpWCap (M.sampMacro s) = 0)
    (hQL : ∀ g, macroCompLen fig8SharpOpMacroLDyn sL₂ qL₂ (M.queryMacro g) + 6 ≤ qL₁ g)
    (hQW : ∀ g, compOpW fig8SharpOpWCap (M.queryMacro g) = 0)
    (hAdapL : macroExprLen fig8SharpOpMacroLDyn A.splitIn +
        macroExprLen fig8SharpOpMacroLDyn A.adaptAIn +
        macroExprLen fig8SharpOpMacroLDyn A.adaptQ +
        macroExprLen fig8SharpOpMacroLDyn A.adaptR +
        macroExprLen fig8SharpOpMacroLDyn A.adaptAOut +
        macroExprLen fig8SharpOpMacroLDyn A.adaptOut ≤ 6200)
    (hAdapW : exprOpW fig8SharpOpWCap A.splitIn + exprOpW fig8SharpOpWCap A.adaptAIn +
        exprOpW fig8SharpOpWCap A.adaptQ + exprOpW fig8SharpOpWCap A.adaptR +
        exprOpW fig8SharpOpWCap A.adaptAOut + exprOpW fig8SharpOpWCap A.adaptOut ≤ 15000)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I₁ G C₁
      .unit .unit .bool .bool) :
    let R := compilePureAuxRed M A R₀
    fig8CW sL₂ qL₂ R.init + fig8CW sL₂ qL₂ R.handle + fig8CW sL₂ qL₂ R.finish ≤
      ckaCW sL₁ qL₁ R₀.init + ckaCW sL₁ qL₁ R₀.handle + ckaCW sL₁ qL₁ R₀.finish + 3000000 := by
  intro R
  have hComp : ∀ {Γ t} (c : Comp _ I₁ Γ t),
      fig8CW sL₂ qL₂ (compilePureAuxComp M c) ≤ ckaCW sL₁ qL₁ c :=
    cWeight_compilePureAuxComp_le M fig8SharpOpMacroLDyn fig8SharpOpWCap sL₂ qL₂
      ckaOpL ckaOpW sL₁ qL₁
      hOpL hOpW
      hSL hSW hQL hQW
  have hI := hComp R₀.init
  have hH := hComp R₀.handle
  have hF := hComp R₀.finish
  dsimp only [R, compilePureAuxRed, fig8CW, cWeight, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
    callAdaptR, macroCompLen, macroExprLen, compOpW, exprOpW] at hI hH hF ⊢
  rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM,
    Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM,
    Computational.Proofs.WordRAM.Session.TightAdviceMacro.macroCompLen_renameM,
    macroExprLen_renameM, macroExprLen_renameM, macroExprLen_renameM, macroExprLen_renameM,
    macroExprLen_renameM, compOpW_renameM, compOpW_renameM, compOpW_renameM,
    exprOpW_renameM, exprOpW_renameM, exprOpW_renameM, exprOpW_renameM, exprOpW_renameM]
  omega

/-- **Single-session `M1` transfer for `dynFig8SingleRed (compileCkaAtomic ...)`**. -/
theorem dynFig8SingleRed_compileCkaAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    434 * (liftCompLen (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := CkaG Pt) hℓ
    (ckaTargetIface ℓ Pt) (fun _ => 1100) (fun _ => 1124) (fun _ => le_rfl)
    (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀)
  have hEq : compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀ =
      compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [compileCkaAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  dsimp only; rw [hEq] at h1 ⊢
  obtain ⟨hMSp, hMAQ, hMAR, _, _⟩ := fig8Adapters_macro_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨_, hWSp, _, _, _, _, _, _, _, _, _⟩ := fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have h2 := fig8CW_compilePureAuxRed_cka_le idOf B0
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    sharpSampM (fun _ => 1124) ckaSampL (fun _ => 1150)
    (ckaOpMacro_macroLen idOf B0)
    (ckaOpMacro_opW_sharp idOf B0)
    (fun s => by cases s <;> (dsimp only [ckaPureAuxBundle, ckaSampMacro, macroCompLen, macroExprLen, sharpSampM, ckaSampL]; omega))
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> (dsimp only [ckaPureAuxBundle, macroCompLen, macroExprLen]; omega))
    (fun g => by cases g <;> rfl)
    (by dsimp only [ckaToFig8Adapters, macroExprLen]; omega)
    (by dsimp only [ckaToFig8Adapters, fig8AdaptQ, fig8AdaptR, exprOpW]; omega) R₀
  refine h1.trans (Nat.le_trans (Nat.add_le_add_right h2 60000) ?_)
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _

/-- **Single-session `M1` transfer for `dynFig8SingleRed (compileCkaDFAtomic ...)`**. -/
theorem dynFig8SingleRed_compileCkaDFAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    434 * (liftCompLen (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (ckaTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (CkaG Pt))
          (sessTblL ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (CkaG Pt) (ckaTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := CkaG Pt) hℓ
    (ckaTargetIface ℓ Pt) (fun _ => 1100) (fun _ => 1124) (fun _ => le_rfl)
    (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀)
  have hEq : compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀ =
      compilePureAuxRed (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [compileCkaDFAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  dsimp only; rw [hEq] at h1 ⊢
  obtain ⟨hMSp, _, _, hMAQ, hMAR⟩ := fig8Adapters_macro_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨_, hWSp, _, _, _, _, _, _, _, _, _⟩ := fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have h2 := fig8CW_compilePureAuxRed_cka_le idOf B0
    (ckaPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    sharpSampM (fun _ => 1124) ckaSampL (fun _ => 1150)
    (ckaOpMacro_macroLen idOf B0)
    (ckaOpMacro_opW_sharp idOf B0)
    (fun s => by cases s <;> (dsimp only [ckaPureAuxBundle, ckaSampMacro, macroCompLen, macroExprLen, sharpSampM, ckaSampL]; omega))
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> (dsimp only [ckaPureAuxBundle, macroCompLen, macroExprLen]; omega))
    (fun g => by cases g <;> rfl)
    (by dsimp only [ckaDFToFig8Adapters, macroExprLen]; omega)
    (by dsimp only [ckaDFToFig8Adapters, fig8AdaptQDF, fig8AdaptRDF, exprOpW]; omega) R₀
  refine h1.trans (Nat.le_trans (Nat.add_le_add_right h2 60000) ?_)
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _

/-- **Single-session `M1` transfer for `dynFig8SingleRed (compilePrngAtomic ...)`**. -/
theorem dynFig8SingleRed_compilePrngAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    434 * (liftCompLen (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := PrngG Pt) hℓ
    (prngTargetIface ℓ Pt) (fun _ => 1100) (fun _ => 1124) (fun _ => le_rfl)
    (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀)
  have hEq : compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀ =
      compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [compilePrngAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  dsimp only; rw [hEq] at h1 ⊢
  obtain ⟨hMSp, hMAQ, hMAR, _, _⟩ := fig8Adapters_macro_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨_, hWSp, _, _, _, _, _, _, _, _, _⟩ := fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have h2 := fig8CW_compilePureAuxRed_cka_le idOf B0
    (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    sharpSampM (fun _ => 1124) ckaSampL (fun _ => 1150)
    (ckaOpMacro_macroLen idOf B0)
    (ckaOpMacro_opW_sharp idOf B0)
    (fun s => by cases s <;> (dsimp only [prngPureAuxBundle, prngSampMacro, macroCompLen, macroExprLen, sharpSampM, ckaSampL]; omega))
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> (dsimp only [prngPureAuxBundle, macroCompLen, macroExprLen]; omega))
    (fun g => by cases g <;> rfl)
    (by dsimp only [ckaToFig8Adapters, macroExprLen]; omega)
    (by dsimp only [ckaToFig8Adapters, fig8AdaptQ, fig8AdaptR, exprOpW]; omega) R₀
  refine h1.trans (Nat.le_trans (Nat.add_le_add_right h2 60000) ?_)
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _

/-- **Single-session `M1` transfer for `dynFig8SingleRed (compilePrngDFAtomic ...)`**. -/
theorem dynFig8SingleRed_compilePrngDFAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    434 * (liftCompLen (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (prngTargetIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PrngG Pt))
          (sessTblL ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PrngG Pt) (prngTargetIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := PrngG Pt) hℓ
    (prngTargetIface ℓ Pt) (fun _ => 1100) (fun _ => 1124) (fun _ => le_rfl)
    (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀)
  have hEq : compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀ =
      compilePureAuxRed (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [compilePrngDFAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  dsimp only; rw [hEq] at h1 ⊢
  obtain ⟨hMSp, _, _, hMAQ, hMAR⟩ := fig8Adapters_macro_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨_, hWSp, _, _, _, _, _, _, _, _, _⟩ := fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have h2 := fig8CW_compilePureAuxRed_cka_le idOf B0
    (prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    sharpSampM (fun _ => 1124) ckaSampL (fun _ => 1150)
    (ckaOpMacro_macroLen idOf B0)
    (ckaOpMacro_opW_sharp idOf B0)
    (fun s => by cases s <;> (dsimp only [prngPureAuxBundle, prngSampMacro, macroCompLen, macroExprLen, sharpSampM, ckaSampL]; omega))
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> (dsimp only [prngPureAuxBundle, macroCompLen, macroExprLen]; omega))
    (fun g => by cases g <;> rfl)
    (by dsimp only [ckaDFToFig8Adapters, macroExprLen]; omega)
    (by dsimp only [ckaDFToFig8Adapters, fig8AdaptQDF, fig8AdaptRDF, exprOpW]; omega) R₀
  refine h1.trans (Nat.le_trans (Nat.add_le_add_right h2 60000) ?_)
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _

/-- **Single-session `M1` transfer for `dynFig8SingleRed (compileFsAtomic ...)`**. -/
theorem dynFig8SingleRed_compileFsAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    434 * (liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := FsG Pt ℓ) hℓ
    (fsaeadHeaderIface ℓ Pt) (fun _ => 1100) (fun _ => 1124) (fun _ => le_rfl)
    (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀)
  have hEq : compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀ =
      compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [compileFsAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  dsimp only; rw [hEq] at h1 ⊢
  obtain ⟨hMSp, hMAQ, hMAR, _, _⟩ := fig8Adapters_macro_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨_, hWSp, _, _, _, _, _, _, _, _, _⟩ := fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have h2 := fig8CW_compilePureAuxRed_cka_le idOf B0
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    sharpSampM (fun _ => 1124) ckaSampL (fun _ => 1150)
    (ckaOpMacro_macroLen idOf B0)
    (ckaOpMacro_opW_sharp idOf B0)
    (fun s => by cases s <;> (dsimp only [fsPureAuxBundle, fsSampMacro, macroCompLen, macroExprLen, sharpSampM, ckaSampL]; omega))
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> (dsimp only [fsPureAuxBundle, macroCompLen, macroExprLen]; omega))
    (fun g => by cases g <;> rfl)
    (by dsimp only [ckaToFig8Adapters, macroExprLen]; omega)
    (by dsimp only [ckaToFig8Adapters, fig8AdaptQ, fig8AdaptR, exprOpW]; omega) R₀
  refine h1.trans (Nat.le_trans (Nat.add_le_add_right h2 60000) ?_)
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _

/-- **Single-session `M1` transfer for `dynFig8SingleRed (compileFsDFAtomic ...)`**. -/
theorem dynFig8SingleRed_compileFsDFAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey)
    (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    434 * (liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := FsG Pt ℓ) hℓ
    (fsaeadHeaderIface ℓ Pt) (fun _ => 1100) (fun _ => 1124) (fun _ => le_rfl)
    (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀)
  have hEq : compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀ =
      compilePureAuxRed (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R₀ := by
    dsimp only [compileFsDFAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
  dsimp only; rw [hEq] at h1 ⊢
  obtain ⟨hMSp, _, _, hMAQ, hMAR⟩ := fig8Adapters_macro_bounds (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  obtain ⟨_, hWSp, _, _, _, _, _, _, _, _, _⟩ := fig8Adapters_opW_litW (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have h2 := fig8CW_compilePureAuxRed_cka_le idOf B0
    (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256)))
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    sharpSampM (fun _ => 1124) ckaSampL (fun _ => 1150)
    (ckaOpMacro_macroLen idOf B0)
    (ckaOpMacro_opW_sharp idOf B0)
    (fun s => by cases s <;> (dsimp only [fsPureAuxBundle, fsSampMacro, macroCompLen, macroExprLen, sharpSampM, ckaSampL]; omega))
    (fun s => by cases s <;> rfl)
    (fun g => by cases g <;> (dsimp only [fsPureAuxBundle, macroCompLen, macroExprLen]; omega))
    (fun g => by cases g <;> rfl)
    (by dsimp only [ckaDFToFig8Adapters, macroExprLen]; omega)
    (by dsimp only [ckaDFToFig8Adapters, fig8AdaptQDF, fig8AdaptRDF, exprOpW]; omega) R₀
  refine h1.trans (Nat.le_trans (Nat.add_le_add_right h2 60000) ?_)
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (by decide) _

/-- Trivial `fig8CW` bound for `dummyFig8SmRed` and `dummyFig8SmDFRed`. -/
theorem dynFig8SingleRed_dummyFig8SmRed_cw_le [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (hℓ : ℓ < 10 ^ 6) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I)))
    434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤ 200000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := W) hℓ I chalLen
    (fun g => chalLen g + 24) (fun _ => le_rfl)
    (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I))
  refine h1.trans ?_
  dsimp only [dummyFig8SmRed, fig8CW, cWeight, macroCompLen, macroExprLen, compOpW, exprOpW]; omega

theorem dynFig8SingleRed_dummyFig8SmDFRed_cw_le [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (hℓ : ℓ < 10 ^ 6) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I)))
    434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
        compOpW (sessOpWTight ℓ) RS.finish) ≤ 200000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := W) hℓ I chalLen
    (fun g => chalLen g + 24) (fun _ => le_rfl)
    (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I))
  refine h1.trans ?_
  dsimp only [dummyFig8SmDFRed, fig8CW, cWeight, macroCompLen, macroExprLen, compOpW, exprOpW]; omega

end CkaTransfers

end Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros

