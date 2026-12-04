/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Unified Relational `SuppE`/`SuppC`/`SuppE2E`/`SuppC2E` Engine & Multi-Invariant Preservation
(`AutoCompHaltedPrefixSuppBase`)

Single-pass engine proving `PrefixKeyLenInv`, `PrefixListClamps`, `PrefixKiRespLenInv`,
`PrefixHandleAnsPost`, and `E2EDrvShort` (`PrefixShortKeysInv`) across all 13 PQXDH branches,
all 7 driver subprograms, and all 4 phases of `redsHalted.prefixRed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase

@[local simp] private theorem any_env_get_zero {S₀ : _root_.ReductionDsl.Sig}
    {a : _root_.ReductionDsl.Ty S₀} {Γ : List (_root_.ReductionDsl.Ty S₀)}
    (x : a.denote) (ρ : _root_.ReductionDsl.Env Γ) :
    (_root_.ReductionDsl.Env.cons x ρ).get .zero = x := rfl

@[local simp] private theorem any_env_get_succ {S₀ : _root_.ReductionDsl.Sig}
    {a b : _root_.ReductionDsl.Ty S₀} {Γ : List (_root_.ReductionDsl.Ty S₀)}
    (x : a.denote) (ρ : _root_.ReductionDsl.Env Γ) (w : _root_.ReductionDsl.Var Γ b) :
    (_root_.ReductionDsl.Env.cons x ρ).get (.succ w) = ρ.get w := rfl

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Bytes Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var
  atomicBaseSamplers atomicE2EOps atomicPureOps atomicSig bits bundleOfV bundleT drKeyOfV drKeyT
  e2eSessionTargetIface findML get_top2Ren hdrOfV hdrT keyIndQT keyIndRT keyIndRdec liftRen PB
  prefixCtxT sidT smQT)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (E2ECryptoOp E2EPureOp e2eOps e2ePureOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted
  redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhE2EMirrorE drvBase drvCorrPrins
  drvRevSpks e2eDrvStateTy e2eMirrorBaseTy kqAsGenOPK? kqAsGenSPK? kqAsInitPrin? kqAsInitiateNoOPK?
  kqAsInitiateOPK? kqInitSend? kqR1 kqR2 kqR3 kqR4 kqR5 krAsBundleResp? krAsHdrResp?
  krAsInitPrinResp? krAsPkResp? krR1 krR2 krR3 krR4 krR5 mbBundles mbOpks mbPrins mbSends miSetGsE
  optSumLeft? optSumRight? optZipE sumLeft? sumRight?)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListSetE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps atomicSmQT atomicSmRT
  haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (finishLocalSmE2EE finishLocalSmInTy
  prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy emptyDrvStateHaltedE
  extSmStepHaltedC kiStepBodyClampedC kiStepHaltedClampedC localStartBodyClampedC
  localStartHaltedClampedC promoteSlotKHaltedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castExpr lift1Comp lift1Expr
  lift1Expr_eval liftE2EExpr liftE2EExpr_eval liftE2EOp liftSessionComp)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (emptySmRespE)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE drvSetStE e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG pqxdhRevealSpkStepC pqxdhRevealSpkStepG pqxdhTestStepC pqxdhTestStepG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel initiateNoOpkBFuel initiateOpkBFuel natEqE
  registerB revealBFuel revealDh1KeyRealB revealSpkBFuel ro1KeyRealB testBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext acceptKeysC bePqPk bePqSig bePqSk beSetRevE
  beSpkPk beSpkSig beSpkSk bindV bndIkB bndOpkB bndPqB bndPqId bndSpkB bndSpkId caseOptV
  checkSeenEFuel e2eInitiatorEntryTy e2eKeyIndStateTy e2eRespEntryTy eCaseOpt eFind eLet eMap
  env_get_succ env_get_zero eval_v_cons eval_v_refl ext_refl_wk ext_step_wk finValE findMV hdrEkA
  hdrIkA hdrOpkId hdrPqId hdrSpkId ieEkSk ieFresh ieHdr ieHonPeer ieOpkHon iePeerIk iePeerOpk
  iePeerPq iePeerSpk iePqHon ieRand ieReal ieRev ieSetRandE ieSetRevE ieSetTestedE ieSid ieSpkHon
  ieTested isNoneE isSomeE letV mkStepAPqxdhHooks oePk oeSetConsE optMapE partnerRandKeyCFuel peIkPk
  peSec0 peSecSign peSetCorrE peSignPk rAcceptFreshE rBundleE rCorrE rDrKeyE rHdrE rInitPrinE
  rInitUnfreshE rNoneE rPkE rSpkSkE reHdr reIk reOpk rePq reRand reReal reRev reSendHon reSetRandE
  reSetRevE reSetTestedE reSid reSpk reTested recordRespCFuel rsE sBytes32C sDrKey96C sKemKeyGenC
  setAcceptNoOpkE setAcceptOpkE setAdvE setOpkE setPrinE setRespE setSessE setSpkE stAdv stOpk
  stPrin stResp stSecb stSeen stSess stSpk v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted
  prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepC finishStartSpkC promoteSlotKE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhE2EGuardE drvB drvInstMeta drvInsts
  drvSetInstMetaE drvSetInstsAndMetaE drvSetInstsAndPausedE drvSt finishStartSlotE
  finishStartSpkGenE listSnocE miHdr miIdA miIdB miSid miSpkCoins optPu32EqE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftEnv liftEnv_get liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar pullEnv renComp renExpr renExpr_eval wk1Comp wk1Expr
  wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl SampQTbl TEmbed
  guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2ePbTake e2eRawTbl e2eRest modelRawTbl
  pqxdhRawEntry pqxdhRawPost)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono bits_two_pow natToBits_length_le_bits)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (encode_nat_len)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (bundle32OkPureE
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded pbytesLen32PureOp qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PSuppNF lowerPrefixOpC
  prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixKeyLenInv PrefixStateSem prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl gsupp_inlR_eq wireEval_renameM)

/-- Tight `≤ 32`-byte bound on all three components `(rk, (ck, pk))` of a `DRKey` tuple. -/
@[expose] def DrKeyLen32 (dk : List UInt8 × (List UInt8 × List UInt8)) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- The `appendL (nInst + 1)` length clamps on `insts`, `instMeta`, and `sessH`. -/
@[expose] def PrefixListClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  s.1.2.2.2.1.length ≤ nInst + 1 ∧
    s.1.2.2.2.2.1.length ≤ nInst + 1 ∧
    s.2.length ≤ nInst + 1

/-- Driver-part (`insts`, `instMeta`) of `PrefixListClamps`. -/
@[expose] def DrvInstClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (d : (drvTy S ℓ Pt).denote) : Prop :=
  d.2.2.2.1.length ≤ nInst + 1 ∧ d.2.2.2.2.1.length ≤ nInst + 1

/-- Combined semantic invariant `PrefixKeyLenInv ∧ PrefixListClamps nInst`. -/
@[expose] def PrefixKeyLenAndClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 ∧
    PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst s

/-- Inductive secret-key and `DRKey` byte-length invariant (`≤ 32` bytes per field). -/
@[expose] def PrefixKiRespLenInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.1.length ≤ 32) ∧
    (∀ s ∈ st.2.2.2.2.1,
      DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
    (∀ r ∈ st.2.2.2.2.2.1,
      DrKeyLen32 r.2.2.2.2.2.2.2.1 ∧
      DrKeyLen32 r.2.2.2.2.2.2.2.2.1)

/-- `PrefixKiRespLenInv` projected onto `PrefixExecSigmaTy`. -/
@[expose] def SigmaKiRespLenInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1

/-- Combined inductive invariant `PrefixKeyLenAndClamps nInst ∧ SigmaKiRespLenInv`. -/
@[expose] def PrefixKeyAndKiRespInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (nInst : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKeyLenAndClamps nInst s ∧ SigmaKiRespLenInv s

section SuppEngine

private theorem compUnInl_wireEval {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c)
      (ρ : Env Γ),
      wireEval (compUnInl c h) ρ = wireEval c ρ
  | _, _, .ret e, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval e h ρ]
  | _, _, .sample _ e, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval e h ρ]
  | _, _, .query _ e, h, ρ => by
      dsimp only [compUnInl, wireEval]
      rw [PureifyOps.exprUnInl_eval e h ρ]
  | _, _, .bind c k, h, ρ => by
      simp only [compUnInl, wireEval, compUnInl_wireEval c h.1 ρ]
      exact bind_congr fun x => compUnInl_wireEval k h.2 (.cons x ρ)
  | _, _, .ite b c d, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval b h.1 ρ]
      cases b.eval ρ <;> [exact compUnInl_wireEval d h.2.2 ρ; exact compUnInl_wireEval c h.2.1 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | none => exact compUnInl_wireEval n h.2.1 ρ
      | some x => exact compUnInl_wireEval s h.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval e h.1 ρ]
      cases e.eval ρ with
      | inl x => exact compUnInl_wireEval l h.2.1 (.cons x ρ)
      | inr y => exact compUnInl_wireEval r h.2.2 (.cons y ρ)
  | _, _, .iter _ e body, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval e h.1 ρ]
      congr 1; funext a; exact compUnInl_wireEval body h.2 (.cons a ρ)
  | _, _, .findM _ l p, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval l h.1 ρ]
      congr 1; funext x; exact compUnInl_wireEval p h.2 (.cons x ρ)
  | _, _, .anyM _ l p, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval l h.1 ρ]
      congr 1; funext x; exact compUnInl_wireEval p h.2 (.cons x ρ)
  | _, _, .mapM _ l f, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval l h.1 ρ]
      congr 1; funext x; exact compUnInl_wireEval f h.2 (.cons x ρ)
  | _, _, .consumeFirstM _ l p mk, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval l h.1 ρ]
      have hp : (fun x => wireEval (compUnInl p h.2.1) (.cons x ρ)) =
          fun x => wireEval p (.cons x ρ) :=
        funext fun x => compUnInl_wireEval p h.2.1 (.cons x ρ)
      have hmk : (fun x => (PureifyOps.exprUnInl mk h.2.2).eval (.cons x ρ)) =
          fun x => mk.eval (.cons x ρ) :=
        funext fun x => PureifyOps.exprUnInl_eval mk h.2.2 (.cons x ρ)
      rw [hp, hmk]
  | _, _, .foldM _ l z f, h, ρ => by
      simp only [compUnInl, wireEval, PureifyOps.exprUnInl_eval l h.1 ρ,
        PureifyOps.exprUnInl_eval z h.2.1 ρ]
      congr 1; funext x acc; exact compUnInl_wireEval f h.2.2 (.cons x (.cons acc ρ))

private theorem pureify_inlR_gsupp_eq {Pt : Type} [BitCodec Pt]
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (h1 : CompOps IsInlOp
      (Comp.inlR (prefixOpIface ℓ Pt MP w hw0) (e2eRest ℓ Pt (SessG ℓ))
        (lowerPrefixOpC ℓ Pt MP w hw0 c)))
    (h2 : CompOps IsInlOp (compUnInl _ h1))
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (ρ : Env Γ) :
    gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval (compUnInl (compUnInl _ h1) h2) ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ) := by
  have hw2 := compUnInl_wireEval _ h2 ρ
  have hw1 := compUnInl_wireEval _ h1 ρ
  change gsupp (Iface.addRest (prefixOpIface ℓ Pt MP w hw0) (e2eRest ℓ Pt (SessG ℓ))) A _ = _
  exact (congrArg (gsupp _ A) (hw2.trans hw1)).trans
    (gsupp_inlR_eq (prefixOpIface ℓ Pt MP w hw0) (e2eRest ℓ Pt (SessG ℓ)) A _ ρ)

/-- Exact `gsupp` identity between all four active phases of `liftPureRed2 MP (withCodec2Sat w
(reSampR2 f R₀))` on `prefixLiftIface` and `lowerPrefixOpC` on `prefixOpIface`. -/
theorem liftPureRed2_phases_gsupp_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) :
    let Rp := liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.init ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.init) ρ)) ∧
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.handlePre ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.handlePre) ρ)) ∧
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.resume ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.resume) ρ)) ∧
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.handlePost ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.handlePost) ρ)) := by
  intro Rp
  exact ⟨fun ρ => pureify_inlR_gsupp_eq ℓ MP w hw0 R₀.init _ _ A ρ,
    fun ρ => pureify_inlR_gsupp_eq ℓ MP w hw0 R₀.handlePre _ _ A ρ,
    fun ρ => pureify_inlR_gsupp_eq ℓ MP w hw0 R₀.resume _ _ A ρ,
    fun ρ => pureify_inlR_gsupp_eq ℓ MP w hw0 R₀.handlePost _ _ A ρ⟩

@[expose] def OpPostVal {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (o : O.Op) (v : (O.cod o).denote) : Prop :=
  if h : (tbl o).isSome then
    ∃ (x : (O.dom o).denote) (r : ((tbl o).get h).raw.denote),
      v = ((tbl o).get h).post.eval (.cons r (.cons x .nil))
  else
    True

@[expose] def SuppEBy {S₀ : Sig} {O : Ops S₀}
    (isP : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool)
    (opPost : (o : O.Op) → (O.cod o).denote → Prop) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Env Γ → t.denote → Prop
  | _, _, .var x, ρ, v => v = ρ.get x
  | _, _, .pair a b, ρ, v => ∃ va vb, SuppEBy isP opPost a ρ va ∧ SuppEBy isP opPost b ρ vb ∧ v = (va, vb)
  | _, _, .fst a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = va.1
  | _, _, .snd a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = va.2
  | _, _, .inl a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = .inl va
  | _, _, .inr a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = .inr va
  | _, _, .none, _, v => v = none
  | _, _, .some a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = some va
  | _, _, .letE a b, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ SuppEBy isP opPost b (.cons va ρ) v
  | _, _, .ite c a b, ρ, v =>
      ∃ vc, SuppEBy isP opPost c ρ vc ∧ (if vc then SuppEBy isP opPost a ρ v else SuppEBy isP opPost b ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppEBy isP opPost e ρ ve ∧ match ve with
        | none => SuppEBy isP opPost n ρ v
        | some x => SuppEBy isP opPost s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppEBy isP opPost e ρ ve ∧ match ve with
        | .inl x => SuppEBy isP opPost l (.cons x ρ) v
        | .inr y => SuppEBy isP opPost r (.cons y ρ) v
  | _, _, .appendL K a b, ρ, v =>
      ∃ va vb, SuppEBy isP opPost a ρ va ∧ SuppEBy isP opPost b ρ vb ∧ v = (va ++ vb).take K
  | _, _, .op o a, ρ, v =>
      if isP (.op o a) then v = (Expr.op o a).eval ρ else opPost o v
  | _, _, e, ρ, v =>
      if isP e then v = e.eval ρ else True

abbrev SuppE {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  SuppEBy (fun e => qFree tbl e) (OpPostVal tbl) e ρ v

private theorem suppEBy_eq_eval_of_pure {S₀ : Sig} {O : Ops S₀}
    (isP : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool)
    (opPost : (o : O.Op) → (O.cod o).denote → Prop)
    (hPair : ∀ {Γ a b} (x : Expr O Γ a) (y : Expr O Γ b), isP (.pair x y) = (isP x && isP y))
    (hFst : ∀ {Γ a b} (x : Expr O Γ (.prod a b)), isP (.fst x) = isP x)
    (hSnd : ∀ {Γ a b} (x : Expr O Γ (.prod a b)), isP (.snd x) = isP x)
    (hInl : ∀ {Γ a b} (x : Expr O Γ a), isP (.inl (u := b) x) = isP x)
    (hInr : ∀ {Γ a b} (x : Expr O Γ b), isP (.inr (t := a) x) = isP x)
    (hSome : ∀ {Γ a} (x : Expr O Γ a), isP (.some x) = isP x)
    (hLet : ∀ {Γ a b} (x : Expr O Γ a) (y : Expr O (a :: Γ) b), isP (.letE x y) = (isP x && isP y))
    (hIte : ∀ {Γ t} (c : Expr O Γ .bool) (x y : Expr O Γ t), isP (.ite c x y) = (isP c && isP x && isP y))
    (hOpt : ∀ {Γ a t} (x : Expr O Γ (.opt a)) (n : Expr O Γ t) (s : Expr O (a :: Γ) t),
      isP (.caseOpt x n s) = (isP x && isP n && isP s))
    (hSum : ∀ {Γ a b t} (x : Expr O Γ (.sum a b)) (l : Expr O (a :: Γ) t) (r : Expr O (b :: Γ) t),
      isP (.caseSum x l r) = (isP x && isP l && isP r))
    (hApp : ∀ {Γ a} (K : ℕ) (x y : Expr O Γ (.list a)), isP (.appendL K x y) = (isP x && isP y)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote},
      isP e = true → SuppEBy isP opPost e ρ v → v = e.eval ρ := by
  intro Γ t e
  induction e with
  | var _ => intro _ _ _ hv; exact hv
  | unit => intro _ _ _ _; rfl
  | none => intro _ _ _ hv; exact hv
  | pair a b iha ihb =>
      intro ρ _ h hv; rw [hPair] at h; obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h; exact Prod.ext (iha ρ ha hva) (ihb ρ hb hvb)
  | fst a iha => intro ρ _ h hv; rw [hFst] at h; obtain ⟨va, hva, rfl⟩ := hv; exact congrArg Prod.fst (iha ρ h hva)
  | snd a iha => intro ρ _ h hv; rw [hSnd] at h; obtain ⟨va, hva, rfl⟩ := hv; exact congrArg Prod.snd (iha ρ h hva)
  | inl a iha => intro ρ _ h hv; rw [hInl] at h; obtain ⟨va, hva, rfl⟩ := hv; exact congrArg Sum.inl (iha ρ h hva)
  | inr a iha => intro ρ _ h hv; rw [hInr] at h; obtain ⟨va, hva, rfl⟩ := hv; exact congrArg Sum.inr (iha ρ h hva)
  | some a iha => intro ρ _ h hv; rw [hSome] at h; obtain ⟨va, hva, rfl⟩ := hv; exact congrArg some (iha ρ h hva)
  | letE a b iha ihb =>
      intro ρ _ h hv; rw [hLet] at h; obtain ⟨va, hva, hvb⟩ := hv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h; rw [iha ρ ha hva] at hvb; exact ihb _ hb hvb
  | ite c a b ihc iha ihb =>
      intro ρ _ h hv; rw [hIte] at h; obtain ⟨vc, hvc, hbr⟩ := hv
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hca
      rw [ihc ρ hc hvc] at hbr; dsimp only [Expr.eval]
      split_ifs at hbr ⊢ <;> [exact iha ρ ha hbr; exact ihb ρ hb hbr]
  | caseOpt e n s ihe ihn ihs =>
      intro ρ _ h hv; rw [hOpt] at h; obtain ⟨ve, hve, hbr⟩ := hv
      obtain ⟨he0, hs⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.1 he0
      rw [ihe ρ he hve] at hbr; dsimp only [Expr.eval]
      cases hOpt' : e.eval ρ with
      | none => rw [hOpt'] at hbr; exact ihn ρ hn hbr
      | some x => rw [hOpt'] at hbr; exact ihs (.cons x ρ) hs hbr
  | caseSum e l r ihe ihl ihr =>
      intro ρ _ h hv; rw [hSum] at h; obtain ⟨ve, hve, hbr⟩ := hv
      obtain ⟨he0, hr⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨he, hl⟩ := Bool.and_eq_true_iff.1 he0
      rw [ihe ρ he hve] at hbr; dsimp only [Expr.eval]
      cases hSum' : e.eval ρ with
      | inl x => rw [hSum'] at hbr; exact ihl (.cons x ρ) hl hbr
      | inr y => rw [hSum'] at hbr; exact ihr (.cons y ρ) hr hbr
  | appendL _ a b iha ihb =>
      intro ρ _ h hv; rw [hApp] at h; obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h; rw [iha ρ ha hva, ihb ρ hb hvb]; rfl
  | op _ _ _ => intro _ _ h hv; simp only [SuppEBy, h, ↓reduceIte] at hv; exact hv
  | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro _ _ h hv; simp only [SuppEBy, h, ↓reduceIte] at hv; exact hv

@[expose] def SuppC {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} (tbl : OpQTbl O T') :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → t.denote → Prop
  | _, _, .ret e, ρ, v => SuppE tbl e ρ v
  | _, _, .bind c k, ρ, v => ∃ vc, SuppC tbl c ρ vc ∧ SuppC tbl k (.cons vc ρ) v
  | _, _, .ite b c d, ρ, v =>
      ∃ vb, SuppE tbl b ρ vb ∧ (if vb then SuppC tbl c ρ v else SuppC tbl d ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | none => SuppC tbl n ρ v
        | some x => SuppC tbl s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | .inl x => SuppC tbl l (.cons x ρ) v
        | .inr y => SuppC tbl r (.cons y ρ) v
  | _, _, .findM K l _, ρ, v =>
      ∃ vl, SuppE tbl l ρ vl ∧ ∀ x, v = some x → x ∈ vl.take K
  | _, _, _, _, _ => True

theorem liftE_of_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e := by
  cases e with
  | op o a =>
      have ho : (tbl o).isSome = false := by
        dsimp only [qFree] at h
        cases h0 : (tbl o).isSome
        · rfl
        · simp [h0] at h
      simp [liftE, ho, guardQ, h]
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ => simp [liftE, guardQ, h]

theorem suppE_eval_of_qFree {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      qFree tbl e = true → SuppE tbl e ρ (e.eval ρ)
  | _, _, .var _, _, _ => rfl
  | _, _, .none, _, _ => rfl
  | _, _, .pair a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, b.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b ρ hb, rfl⟩
  | _, _, .fst a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .snd a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .inl a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .inr a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .some a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .letE a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b _ hb⟩
  | _, _, .ite c a b, ρ, h => by
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hca
      refine ⟨c.eval ρ, suppE_eval_of_qFree tbl c ρ hc, ?_⟩
      dsimp only [Expr.eval]
      split_ifs <;> [exact suppE_eval_of_qFree tbl a ρ ha; exact suppE_eval_of_qFree tbl b ρ hb]
  | _, _, .caseOpt e n s, ρ, h => by
      obtain ⟨he0, hs⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.1 he0
      refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ he, ?_⟩
      dsimp only [Expr.eval]
      cases e.eval ρ with
      | none => exact suppE_eval_of_qFree tbl n ρ hn
      | some x => exact suppE_eval_of_qFree tbl s (.cons x ρ) hs
  | _, _, .caseSum e l r, ρ, h => by
      obtain ⟨he0, hr⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨he, hl⟩ := Bool.and_eq_true_iff.1 he0
      refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ he, ?_⟩
      dsimp only [Expr.eval]
      cases e.eval ρ with
      | inl x => exact suppE_eval_of_qFree tbl l (.cons x ρ) hl
      | inr y => exact suppE_eval_of_qFree tbl r (.cons y ρ) hr
  | _, _, .appendL _ a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, b.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b ρ hb, rfl⟩
  | _, _, .op _ _, _, h => by simp [SuppE, SuppEBy, h]
  | _, _, .unit, _, h | _, _, .bool _, _, h | _, _, .nat _, _, h | _, _, .nil, _, h
  | _, _, .add _ _, _, h | _, _, .sub _ _, _, h | _, _, .mulK _ _, _, h | _, _, .divK _ _, _, h
  | _, _, .modK _ _, _, h | _, _, .lt _ _, _, h | _, _, .eqN _ _, _, h | _, _, .not _, _, h
  | _, _, .and _ _, _, h | _, _, .cons _ _, _, h | _, _, .len _, _, h | _, _, .take _ _, _, h
  | _, _, .findB _ _ _, _, h | _, _, .anyB _ _ _, _, h | _, _, .mapB _ _ _, _, h
  | _, _, .foldrB _ _ _ _, _, h | _, _, .tconst _, _, h | _, _, .tget _ _, _, h
  | _, _, .tset _ _ _, _, h => by simp [SuppE, SuppEBy, h]

theorem suppE_eq_eval_of_qFree {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote}
    (h : qFree tbl e = true) (hv : SuppE tbl e ρ v) : v = e.eval ρ :=
  suppEBy_eq_eval_of_pure (fun e => qFree tbl e) (OpPostVal tbl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    e ρ h hv

theorem wireEval_wk1_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I₀ Γ t) (x : a.denote)
    (ρ : Env Γ) :
    wireEval (Comp.wk1 (a := a) c) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM c (fun _ _ => rfl)

theorem wireEval_rn1_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I₀ (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons y ρ)) =
      wireEval c (.cons x ρ) :=
  wireEval_renameM c (fun ⦃_⦄ w => by cases w <;> rfl)

theorem gsupp_liftE_catchall {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A₀ : AnsPred (withOpQ I E tbl stbl)) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote}
    (hSupp : SuppE tbl e ρ v = if qFree tbl e then v = e.eval ρ else True)
    (hv : v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ)) :
    SuppE tbl e ρ v := by
  rw [hSupp]
  by_cases hqf : qFree tbl e = true
  · rw [liftE_of_qFree I E tbl stbl e hqf] at hv
    simp only [hqf, ↓reduceIte]
    exact mem_gsupp_pure hv
  · simp [hqf]

theorem gsupp_liftE_sub_suppE {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A₀ : AnsPred (withOpQ I E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ) →
      SuppE tbl e ρ v := by
  intro Γ t e
  induction e with
  | var _ => intro _ _ hv; exact mem_gsupp_pure hv
  | none => intro _ _ hv; exact mem_gsupp_pure hv
  | pair a b iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.pair a b) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.pair a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        rw [wireEval_wk1_eq] at hvb
        exact ⟨va, vb, iha ρ hva, ihb ρ hvb, mem_gsupp_pure hv⟩
  | fst a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.fst a) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.fst a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | snd a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.snd a) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.snd a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | @inl _ _ u a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (Expr.inl (u := u) a) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (Expr.inl (u := u) a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | @inr _ t0 _ a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (Expr.inr (t := t0) a) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (Expr.inr (t := t0) a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | some a iha =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.some a) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.some a) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, mem_gsupp_pure hv⟩
  | letE a b iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.letE a b) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.letE a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        exact ⟨va, iha ρ hva, ihb (.cons va ρ) hv⟩
  | ite c a b ihc iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.ite c a b) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.ite c a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv
        refine ⟨vc, ihc ρ hvc, ?_⟩
        cases vc
        · simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact ihb ρ hv
        · simp only [Expr.eval, Env.get, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact iha ρ hv
  | caseOpt e n s ihe ihn ihs =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.caseOpt e n s) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.caseOpt e n s) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, ihe ρ hve, ?_⟩
        cases ve with
        | none =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_wk1_eq] at hv
            exact ihn ρ hv
        | some x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact ihs (.cons x ρ) hv
  | caseSum e l r ihe ihl ihr =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.caseSum e l r) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.caseSum e l r) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, ihe ρ hve, ?_⟩
        cases ve with
        | inl x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact ihl (.cons x ρ) hv
        | inr y =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact ihr (.cons y ρ) hv
  | appendL K a b iha ihb =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.appendL K a b) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        rw [mem_gsupp_pure hv]
        exact suppE_eval_of_qFree tbl _ ρ hqf
      · have hqf' : qFree tbl (.appendL K a b) = false := Bool.eq_false_iff.mpr hqf
        rw [liftE, guardQ, hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        rw [wireEval_wk1_eq] at hvb
        exact ⟨va, vb, iha ρ hva, ihb ρ hvb, mem_gsupp_pure hv⟩
  | op o a _ =>
      intro ρ v hv
      by_cases hqf : qFree tbl (.op o a) = true
      · rw [liftE_of_qFree I E tbl stbl _ hqf] at hv
        simp only [SuppE, SuppEBy, hqf, ↓reduceIte]
        exact mem_gsupp_pure hv
      · simp only [SuppE, SuppEBy, OpPostVal, hqf]
        by_cases ho : (tbl o).isSome = true
        · rw [liftE] at hv
          simp only [ho, ↓reduceDIte] at hv ⊢
          dsimp only [wireEval, withOpQ, OpQ.postE] at hv
          obtain ⟨va, -, hv⟩ := mem_gsupp_bind hv
          obtain ⟨r, -, hv⟩ := mem_gsupp_bind hv
          have hvEq := mem_gsupp_pure hv
          exact ⟨va, r, hvEq.trans (Expr.renameM_eval ((tbl o).get ho).post (get_top2Ren r va ρ))⟩
        · simp [ho]
  | unit | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro ρ v hv
      exact gsupp_liftE_catchall I E tbl stbl A₀ _ ρ rfl hv

theorem mem_gsupp_findML_some {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A₀ : AnsPred I) {α : Type}
    (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (xs : List α) {v : Option α},
      v ∈ gsupp I A₀ (findML p xs) → ∀ x, v = some x → x ∈ xs
  | [], _, hv, _, hEq0 => by
      have hEq := mem_gsupp_pure hv
      rw [hEq0] at hEq
      cases hEq
  | y :: xs, _, hv, x, hEq0 => by
      dsimp only [findML] at hv
      obtain ⟨b, -, hbr⟩ := mem_gsupp_bind hv
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        exact List.mem_cons.mpr (Or.inr (mem_gsupp_findML_some A₀ p xs hbr x hEq0))
      · simp only [↓reduceIte] at hbr
        have hEq := mem_gsupp_pure hbr
        rw [hEq0] at hEq
        injection hEq with hxy
        exact List.mem_cons.mpr (Or.inl hxy)

theorem gsupp_liftC_reSampC_sub_suppC {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl (reSampI I f) T') (A₀ : AnsPred (withOpQ (reSampI I f) E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ (reSampI I f) E tbl stbl) A₀
        (wireEval (liftC (reSampI I f) E tbl stbl (reSampC f c)) ρ) →
      SuppC tbl c ρ v
  | _, _, .ret e, ρ, _, hv =>
      gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ e ρ hv
  | _, _, .bind c k, ρ, _, hv => by
      dsimp only [reSampC, liftC, wireEval] at hv
      obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv
      exact ⟨vc, gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ c ρ hvc,
        gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ k (.cons vc ρ) hv⟩
  | _, _, .ite b c d, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv
      by_cases hqf : qFree tbl b = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨b.eval ρ, suppE_eval_of_qFree tbl b ρ hqf, ?_⟩
        split_ifs at hv ⊢ <;>
          [exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ c ρ hv;
           exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ d ρ hv]
      · have hqf' : qFree tbl b = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        refine ⟨vb, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ b ρ hvb, ?_⟩
        cases vb
        · simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ d ρ hv
        · simp only [Expr.eval, Env.get, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq] at hv
          exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ c ρ hv
  | _, _, .caseOpt e n s, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv
      by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hOpt : e.eval ρ with
        | none =>
            rw [hOpt] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ n ρ hv
        | some x =>
            rw [hOpt] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ s (.cons x ρ) hv
      · have hqf' : qFree tbl e = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve with
        | none =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_wk1_eq] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ n ρ hv
        | some x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ s (.cons x ρ) hv
  | _, _, .caseSum e l r, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv
      by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hSum : e.eval ρ with
        | inl x =>
            rw [hSum] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ l (.cons x ρ) hv
        | inr y =>
            rw [hSum] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ r (.cons y ρ) hv
      · have hqf' : qFree tbl e = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve with
        | inl x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ l (.cons x ρ) hv
        | inr y =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq] at hv
            exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ r (.cons y ρ) hv
  | _, _, .findM K l p, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv
      by_cases hqf : qFree tbl l = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        exact ⟨l.eval ρ, suppE_eval_of_qFree tbl l ρ hqf,
          mem_gsupp_findML_some A₀ _ ((l.eval ρ).take K) hv⟩
      · have hqf' : qFree tbl l = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vl, hvl, hv⟩ := mem_gsupp_bind hv
        exact ⟨vl, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ l ρ hvl,
          mem_gsupp_findML_some A₀ _ (vl.take K) hv⟩
  | _, _, .sample _ _, _, _, _ | _, _, .query _ _, _, _, _ | _, _, .iter _ _ _, _, _, _
  | _, _, .anyM _ _ _, _, _, _ | _, _, .mapM _ _ _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _, _ | _, _, .foldM _ _ _ _, _, _, _ => trivial

end SuppEngine

section LiftE2ESupp

@[expose] def E2EPureExpr {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      Expr (e2eOps ℓ P C K decT encT) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op (Sum.inl _) a => E2EPureExpr a
  | _, _, .op (Sum.inr _) _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => E2EPureExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => E2EPureExpr a && E2EPureExpr b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => E2EPureExpr a && E2EPureExpr b && E2EPureExpr c

@[expose] def E2EOpPostVal {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (o : (e2eOps ℓ P C K decT encT).Op) →
      ((e2eOps ℓ P C K decT encT).cod o).denote → Prop
  | .inr (.inr .x25519Base), v => v.length ≤ 32
  | .inr (.inr .sigSign), v => v.length ≤ 64
  | .inr (.inr .kemKeyGen), v => v.1.length ≤ 1568 ∧ v.2.length ≤ 3168
  | .inr (.inr .kemEncaps), v => ∀ sc, v = some sc → sc.1.length ≤ 32 ∧ sc.2.length ≤ 1568
  | .inr (.inr .hkdfDerive96), v => DrKeyLen32 v
  | _, _ => True

abbrev SuppE2E {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  SuppEBy (fun e => E2EPureExpr e) E2EOpPostVal e ρ v

@[expose] def SuppC2E {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
      Comp (e2eOps ℓ P C K decT encT) I₀ Γ t → Env Γ → t.denote → Prop
  | _, _, .ret e, ρ, v => SuppE2E e ρ v
  | _, _, .bind c k, ρ, v => ∃ vc, SuppC2E c ρ vc ∧ SuppC2E k (.cons vc ρ) v
  | _, _, .ite b c d, ρ, v =>
      ∃ vb, SuppE2E b ρ vb ∧ (if vb then SuppC2E c ρ v else SuppC2E d ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppE2E e ρ ve ∧ match ve with
        | none => SuppC2E n ρ v
        | some x => SuppC2E s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppE2E e ρ ve ∧ match ve with
        | .inl x => SuppC2E l (.cons x ρ) v
        | .inr y => SuppC2E r (.cons y ρ) v
  | _, _, .findM K l _, ρ, v =>
      ∃ vl, SuppE2E l ρ vl ∧ ∀ x, v = some x → x ∈ vl.take K
  | _, _, _, _, _ => True

@[expose] def unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem cast_symm_cast {α β : Type} (h : α = β) (x : β) :
    cast h (cast h.symm x) = x := by
  cases h; rfl

theorem unliftVal_eq_of_rfl {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (h : (liftTy (Pt := Pt) t).denote = t.denote) (x : t.denote) :
    unliftVal (Pt := Pt) (t := t) (cast h.symm x) = x := by
  unfold unliftVal
  rw [Subsingleton.elim (liftTy_denote_eq (Pt := Pt) t) h]
  exact cast_symm_cast h x

theorem liftVal_unliftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

theorem unliftVal_liftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftVal (Pt := Pt) (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq (liftTy_denote_eq t) (liftVal x)).trans (liftVal_heq x))

theorem unliftVal_prod_fst {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).1 = unliftVal (Pt := Pt) (t := a) p.1 := by
  have h := congrArg Prod.fst (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftVal (Pt := Pt) (t := a)) h
  rwa [unliftVal_liftVal] at h2

theorem unliftVal_prod_snd {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).2 = unliftVal (Pt := Pt) (t := b) p.2 := by
  have h := congrArg Prod.snd (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftVal (Pt := Pt) (t := b)) h
  rwa [unliftVal_liftVal] at h2

theorem unliftVal_prod_eta {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (va : (liftTy (Pt := Pt) a).denote) (vb : (liftTy (Pt := Pt) b).denote) :
    unliftVal (Pt := Pt) (t := .prod a b) (va, vb) =
      (unliftVal (Pt := Pt) (t := a) va, unliftVal (Pt := Pt) (t := b) vb) :=
  Prod.ext (unliftVal_prod_fst (va, vb)) (unliftVal_prod_snd (va, vb))

theorem unliftVal_appendL {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)} (K : ℕ)
    (va vb : (liftTy (Pt := Pt) (.list a)).denote) :
    unliftVal (Pt := Pt) (t := .list a) ((va ++ vb).take K) =
      (unliftVal (Pt := Pt) (t := .list a) va ++ unliftVal (Pt := Pt) (t := .list a) vb).take K := by
  have ha := liftVal_unliftVal (Pt := Pt) (t := .list a) va
  have hb := liftVal_unliftVal (Pt := Pt) (t := .list a) vb
  conv_lhs => rw [← ha, ← hb]
  change unliftVal (Pt := Pt) (t := .list a)
    (List.take K ((unliftVal va).map liftVal ++ (unliftVal vb).map liftVal)) = _
  rw [← List.map_append, ← List.map_take]
  exact unliftVal_liftVal (t := .list a) _

theorem qFree_castExpr {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {t u : Ty S₀} (h : t = u) (e : Expr O Γ t) :
    qFree tbl (castExpr h e) = qFree tbl e := by
  cases h; rfl

theorem qFree_liftE2EExpr {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) e) = E2EPureExpr e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      dsimp only [liftE2EExpr]
      rw [qFree_castExpr, qFree, qFree_castExpr]
      rcases o with p | cc | c
      · have ho : (modelRawTbl ℓ Pt W MP
            (liftE2EOp (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl p))).isSome = false := rfl
        simp only [ho, Bool.not_false, Bool.true_and, E2EPureExpr]
        exact iha
      · cases cc <;> rfl
      · cases c <;> rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      dsimp only [liftE2EExpr, qFree, E2EPureExpr]
      rw [iha, ihb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      dsimp only [liftE2EExpr, qFree, E2EPureExpr]
      rw [iha, ihb, ihc]

theorem qFree_renExpr {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) {Δ : List (Ty S₀)}
      (f : ∀ {τ}, Var Γ τ → Var Δ τ),
      qFree tbl (renExpr f e) = qFree tbl e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op _ _ ih => intro _ f; simp [renExpr, qFree, ih f]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro _ f; exact ih f
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => intro _ f; simp [renExpr, qFree, iha, ihb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro _ f; simp [renExpr, qFree, iha, ihb, ihc]

theorem suppE2E_eq_eval_of_pure {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (ρ : Env Γ) {v : t.denote}
    (h : E2EPureExpr e = true) (hv : SuppE2E e ρ v) : v = e.eval ρ :=
  suppEBy_eq_eval_of_pure (fun e => E2EPureExpr e) E2EOpPostVal
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    e ρ h hv

private theorem suppE_liftE2EExpr_catchall {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (ρ : Env Γ) {v : (liftTy (Pt := Pt) t).denote}
    (hSupp : SuppE2E (Pt := Pt) e ρ (unliftVal (Pt := Pt) v) =
      if E2EPureExpr (Pt := Pt) e then unliftVal (Pt := Pt) v = e.eval ρ else True)
    (hv : SuppE (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) e) (liftEnv (Pt := Pt) ρ) v) :
    SuppE2E (Pt := Pt) e ρ (unliftVal (Pt := Pt) v) := by
  rw [hSupp]
  by_cases hp : E2EPureExpr (Pt := Pt) e = true
  · have hqf : qFree (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) e) = true := by
      rw [qFree_liftE2EExpr MP]; exact hp
    have hvEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) _ _ hqf hv
    rw [liftE2EExpr_eval] at hvEq
    simp only [hp, ↓reduceIte, hvEq, unliftVal_liftVal]
  · simp [hp]

theorem suppE_liftE2EExpr_sub {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
      (ρ : Env Γ) {v : (liftTy (Pt := Pt) t).denote},
      SuppE (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) e) (liftEnv (Pt := Pt) ρ) v →
      SuppE2E (Pt := Pt) e ρ (unliftVal (Pt := Pt) v) := by
  intro Γ t e
  induction e with
  | var x =>
      intro ρ v hv
      have hvEq : v = (liftEnv (Pt := Pt) ρ).get (liftVar x) := hv
      rw [hvEq, liftEnv_get, unliftVal_liftVal]
      rfl
  | @none _ a =>
      intro ρ v hv
      have hvEq : v = liftVal (Pt := Pt) (t := .opt a) none := hv
      rw [hvEq, unliftVal_liftVal]
      rfl
  | pair a b iha ihb =>
      intro ρ v hv
      obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      exact ⟨unliftVal va, unliftVal vb, iha ρ hva, ihb ρ hvb, unliftVal_prod_eta va vb⟩
  | fst a iha =>
      intro ρ v hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact ⟨unliftVal va, iha ρ hva, (unliftVal_prod_fst va).symm⟩
  | snd a iha =>
      intro ρ v hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact ⟨unliftVal va, iha ρ hva, (unliftVal_prod_snd va).symm⟩
  | inl a iha =>
      intro ρ v hv
      obtain ⟨va, hva, rfl⟩ := hv
      refine ⟨unliftVal va, iha ρ hva, ?_⟩
      conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) va]
      exact unliftVal_liftVal (Pt := Pt) (t := .sum _ _) (.inl (unliftVal va))
  | inr a iha =>
      intro ρ v hv
      obtain ⟨va, hva, rfl⟩ := hv
      refine ⟨unliftVal va, iha ρ hva, ?_⟩
      conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) va]
      exact unliftVal_liftVal (Pt := Pt) (t := .sum _ _) (.inr (unliftVal va))
  | some a iha =>
      intro ρ v hv
      obtain ⟨va, hva, rfl⟩ := hv
      refine ⟨unliftVal va, iha ρ hva, ?_⟩
      conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) va]
      exact unliftVal_liftVal (Pt := Pt) (t := .opt _) (some (unliftVal va))
  | letE a b iha ihb =>
      intro ρ v hv
      obtain ⟨va, hva, hvb⟩ := hv
      refine ⟨unliftVal va, iha ρ hva, ?_⟩
      have hvb' : SuppE (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) b)
          (liftEnv (Pt := Pt) (.cons (unliftVal va) ρ)) v := by
        simpa only [liftEnv, liftVal_unliftVal] using hvb
      exact ihb (.cons (unliftVal va) ρ) hvb'
  | ite c a b ihc iha ihb =>
      intro ρ v hv
      obtain ⟨vc, hvc, hbr⟩ := hv
      have hvc' := ihc ρ hvc
      have hvcEq : unliftVal (Pt := Pt) (t := .bool) vc = vc :=
        unliftVal_liftVal (Pt := Pt) (t := .bool) vc
      rw [hvcEq] at hvc'
      refine ⟨vc, hvc', ?_⟩
      cases vc <;> [exact ihb ρ hbr; exact iha ρ hbr]
  | @caseOpt _ a _ e n s ihe ihn ihs =>
      intro ρ v hv
      obtain ⟨ve, hve, hbr⟩ := hv
      refine ⟨unliftVal ve, ihe ρ hve, ?_⟩
      have hveLift := liftVal_unliftVal (Pt := Pt) (t := .opt a) ve
      rcases hOpt : unliftVal (Pt := Pt) (t := .opt a) ve with _ | x
      · rw [hOpt] at hveLift
        dsimp only [liftVal] at hveLift
        rw [← hveLift] at hbr
        exact ihn ρ hbr
      · rw [hOpt] at hveLift
        dsimp only [liftVal] at hveLift
        rw [← hveLift] at hbr
        exact ihs (.cons x ρ) hbr
  | @caseSum _ a b _ e l r ihe ihl ihr =>
      intro ρ v hv
      obtain ⟨ve, hve, hbr⟩ := hv
      refine ⟨unliftVal ve, ihe ρ hve, ?_⟩
      have hveLift := liftVal_unliftVal (Pt := Pt) (t := .sum a b) ve
      rcases hSum : unliftVal (Pt := Pt) (t := .sum a b) ve with x | y
      · rw [hSum] at hveLift
        dsimp only [liftVal] at hveLift
        rw [← hveLift] at hbr
        exact ihl (.cons x ρ) hbr
      · rw [hSum] at hveLift
        dsimp only [liftVal] at hveLift
        rw [← hveLift] at hbr
        exact ihr (.cons y ρ) hbr
  | appendL K a b iha ihb =>
      intro ρ v hv
      obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      exact ⟨unliftVal va, unliftVal vb, iha ρ hva, ihb ρ hvb, unliftVal_appendL K va vb⟩
  | op o a _ =>
      intro ρ v hv
      by_cases hp : E2EPureExpr (.op o a) = true
      · have hqf : qFree (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) (.op o a)) = true := by
          rw [qFree_liftE2EExpr MP]; exact hp
        have hvEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) _ _ hqf hv
        rw [liftE2EExpr_eval] at hvEq
        simp only [SuppE2E, SuppEBy, hp, ↓reduceIte, hvEq, unliftVal_liftVal]
      · simp only [SuppE2E, SuppEBy, hp]
        rcases o with p | cc | c
        · trivial
        · trivial
        · cases c with
          | x25519Base =>
              dsimp only [liftE2EExpr, castExpr, liftE2EOp, SuppE, SuppEBy, qFree, modelRawTbl, e2eRawTbl,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, OpPostVal,
                Option.isSome_some, ↓reduceDIte, Option.get_some, pqxdhRawEntry, pqxdhRawPost,
                e2ePbTake, Expr.eval, Env.get, atomicE2EOps, ReductionDsl.atomicAdapterOps,
                atomicPureOps, Ops.sum, AtomicPureOp.eval] at hv
              obtain ⟨_, r, rfl⟩ := hv
              have hun : unliftVal (ℓ := ℓ) (Pt := Pt)
                  (t := CryptoVerification.E2E.Costed.PB (ℓ := ℓ) 32)
                  (List.take 32 r) = List.take 32 r :=
                unliftVal_liftVal (ℓ := ℓ) (Pt := Pt)
                  (t := CryptoVerification.E2E.Costed.PB (ℓ := ℓ) 32) (List.take 32 r)
              change (unliftVal (ℓ := ℓ) (Pt := Pt)
                (t := CryptoVerification.E2E.Costed.PB (ℓ := ℓ) 32) (List.take 32 r)).length ≤ 32
              rw [hun]
              exact List.length_take_le 32 r
          | sigSign =>
              dsimp only [liftE2EExpr, castExpr, liftE2EOp, SuppE, SuppEBy, qFree, modelRawTbl, e2eRawTbl,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, OpPostVal,
                Option.isSome_some, ↓reduceDIte, Option.get_some, pqxdhRawEntry, pqxdhRawPost,
                e2ePbTake, Expr.eval, Env.get, atomicE2EOps, ReductionDsl.atomicAdapterOps,
                atomicPureOps, Ops.sum, AtomicPureOp.eval] at hv
              obtain ⟨_, r, rfl⟩ := hv
              have hun : unliftVal (ℓ := ℓ) (Pt := Pt)
                  (t := CryptoVerification.E2E.Costed.PB (ℓ := ℓ) 64)
                  (List.take 64 r) = List.take 64 r :=
                unliftVal_liftVal (ℓ := ℓ) (Pt := Pt)
                  (t := CryptoVerification.E2E.Costed.PB (ℓ := ℓ) 64) (List.take 64 r)
              change (unliftVal (ℓ := ℓ) (Pt := Pt)
                (t := CryptoVerification.E2E.Costed.PB (ℓ := ℓ) 64) (List.take 64 r)).length ≤ 64
              rw [hun]
              exact List.length_take_le 64 r
          | kemKeyGen =>
              dsimp only [liftE2EExpr, castExpr, liftE2EOp, SuppE, SuppEBy, qFree, modelRawTbl, e2eRawTbl,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, OpPostVal,
                Option.isSome_some, ↓reduceDIte, Option.get_some, pqxdhRawEntry, pqxdhRawPost,
                e2ePbTake, Expr.eval, Env.get, atomicE2EOps, ReductionDsl.atomicAdapterOps,
                atomicPureOps, Ops.sum, AtomicPureOp.eval] at hv
              obtain ⟨_, r, rfl⟩ := hv
              let tKp : Ty (e2eSig ℓ) :=
                .prod (CryptoVerification.E2E.Costed.PB 1568) (CryptoVerification.E2E.Costed.PB 3168)
              have hun : unliftVal (ℓ := ℓ) (Pt := Pt) (t := tKp)
                  (List.take 1568 r.1, List.take 3168 r.2) =
                  (List.take 1568 r.1, List.take 3168 r.2) :=
                unliftVal_liftVal (ℓ := ℓ) (Pt := Pt) (t := tKp)
                  (List.take 1568 r.1, List.take 3168 r.2)
              change (unliftVal (ℓ := ℓ) (Pt := Pt) (t := tKp)
                (List.take 1568 r.1, List.take 3168 r.2)).1.length ≤ 1568 ∧
                (unliftVal (ℓ := ℓ) (Pt := Pt) (t := tKp)
                (List.take 1568 r.1, List.take 3168 r.2)).2.length ≤ 3168
              rw [hun]
              exact ⟨List.length_take_le 1568 r.1, List.length_take_le 3168 r.2⟩
          | kemEncaps =>
              dsimp only [liftE2EExpr, castExpr, liftE2EOp, SuppE, SuppEBy, qFree, modelRawTbl, e2eRawTbl,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, OpPostVal,
                Option.isSome_some, ↓reduceDIte, Option.get_some, pqxdhRawEntry, pqxdhRawPost,
                e2ePbTake, Expr.eval, Env.get, atomicE2EOps, ReductionDsl.atomicAdapterOps,
                atomicPureOps, Ops.sum, AtomicPureOp.eval] at hv
              obtain ⟨_, r, rfl⟩ := hv
              let tEnc : Ty (e2eSig ℓ) :=
                .opt (.prod (CryptoVerification.E2E.Costed.PB 32)
                  (CryptoVerification.E2E.Costed.PB 1568))
              rcases r with _ | ⟨ss, ct⟩
              · have hun : unliftVal (ℓ := ℓ) (Pt := Pt) (t := tEnc) none = none :=
                  unliftVal_liftVal (ℓ := ℓ) (Pt := Pt) (t := tEnc) none
                intro sc hsc
                change unliftVal (ℓ := ℓ) (Pt := Pt) (t := tEnc) none = some sc at hsc
                rw [hun] at hsc
                cases hsc
              · have hun : unliftVal (ℓ := ℓ) (Pt := Pt) (t := tEnc)
                    (some (List.take 32 ss, List.take 1568 ct)) =
                    some (List.take 32 ss, List.take 1568 ct) :=
                  unliftVal_liftVal (ℓ := ℓ) (Pt := Pt) (t := tEnc)
                    (some (List.take 32 ss, List.take 1568 ct))
                intro sc hsc
                change unliftVal (ℓ := ℓ) (Pt := Pt) (t := tEnc)
                  (some (List.take 32 ss, List.take 1568 ct)) = some sc at hsc
                rw [hun] at hsc
                injection hsc with hEq
                rw [← hEq]
                exact ⟨List.length_take_le 32 ss, List.length_take_le 1568 ct⟩
          | hkdfDerive96 =>
              dsimp only [liftE2EExpr, castExpr, liftE2EOp, SuppE, SuppEBy, qFree, modelRawTbl, e2eRawTbl,
                Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, OpPostVal,
                Option.isSome_some, ↓reduceDIte, Option.get_some, pqxdhRawEntry, pqxdhRawPost,
                e2ePbTake, Expr.eval, Env.get, atomicE2EOps, ReductionDsl.atomicAdapterOps,
                atomicPureOps, Ops.sum, AtomicPureOp.eval] at hv
              obtain ⟨_, r, rfl⟩ := hv
              let tDk : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.drKeyT
              have hun : unliftVal (ℓ := ℓ) (Pt := Pt) (t := tDk)
                  (List.take 32 r.1, (List.take 32 r.2.1, List.take 32 r.2.2)) =
                  (List.take 32 r.1, (List.take 32 r.2.1, List.take 32 r.2.2)) :=
                unliftVal_liftVal (ℓ := ℓ) (Pt := Pt) (t := tDk)
                  (List.take 32 r.1, (List.take 32 r.2.1, List.take 32 r.2.2))
              change DrKeyLen32 (unliftVal (ℓ := ℓ) (Pt := Pt) (t := tDk)
                (List.take 32 r.1, (List.take 32 r.2.1, List.take 32 r.2.2)))
              rw [hun]
              exact ⟨List.length_take_le 32 r.1, List.length_take_le 32 r.2.1,
                List.length_take_le 32 r.2.2⟩
          | _ => trivial
  | unit | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro ρ v hv
      exact suppE_liftE2EExpr_catchall MP _ ρ rfl hv

theorem suppC_liftSessionComp_sub {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t)
      (ρ : Env Γ) {v : (liftTy (Pt := Pt) t).denote},
      SuppC (modelRawTbl ℓ Pt W MP) (liftSessionComp (Pt := Pt) c) (liftEnv (Pt := Pt) ρ) v →
      SuppC2E (Pt := Pt) c ρ (unliftVal (Pt := Pt) v) := by
  intro Γ t c
  induction c with
  | ret e => intro ρ _ hv; exact suppE_liftE2EExpr_sub MP e ρ hv
  | bind c k ihc ihk =>
      intro ρ v hv
      obtain ⟨vc, hvc, hvk⟩ := hv
      refine ⟨unliftVal vc, ihc ρ hvc, ?_⟩
      have hvk' : SuppC (modelRawTbl ℓ Pt W MP) (liftSessionComp (Pt := Pt) k)
          (liftEnv (Pt := Pt) (.cons (unliftVal vc) ρ)) v := by
        simpa only [liftEnv, liftVal_unliftVal] using hvk
      exact ihk (.cons (unliftVal vc) ρ) hvk'
  | ite b c d ihc ihd =>
      intro ρ v hv
      obtain ⟨vb, hvb, hbr⟩ := hv
      have hvb' := suppE_liftE2EExpr_sub MP b ρ hvb
      have hvbEq : unliftVal (Pt := Pt) (t := .bool) vb = vb :=
        unliftVal_liftVal (Pt := Pt) (t := .bool) vb
      rw [hvbEq] at hvb'
      refine ⟨vb, hvb', ?_⟩
      cases vb <;> [exact ihd ρ hbr; exact ihc ρ hbr]
  | @caseOpt _ a _ e n s ihn ihs =>
      intro ρ _ hv
      obtain ⟨ve, hve, hbr⟩ := hv
      refine ⟨unliftVal ve, suppE_liftE2EExpr_sub MP e ρ hve, ?_⟩
      have hveLift := liftVal_unliftVal (Pt := Pt) (t := .opt a) ve
      rcases hOpt : unliftVal (Pt := Pt) (t := .opt a) ve with _ | x
      · rw [hOpt] at hveLift; dsimp only [liftVal] at hveLift; rw [← hveLift] at hbr
        exact ihn ρ hbr
      · rw [hOpt] at hveLift; dsimp only [liftVal] at hveLift; rw [← hveLift] at hbr
        exact ihs (.cons x ρ) hbr
  | @caseSum _ a b _ e l r ihl ihr =>
      intro ρ _ hv
      obtain ⟨ve, hve, hbr⟩ := hv
      refine ⟨unliftVal ve, suppE_liftE2EExpr_sub MP e ρ hve, ?_⟩
      have hveLift := liftVal_unliftVal (Pt := Pt) (t := .sum a b) ve
      rcases hSum : unliftVal (Pt := Pt) (t := .sum a b) ve with x | y
      · rw [hSum] at hveLift; dsimp only [liftVal] at hveLift; rw [← hveLift] at hbr
        exact ihl (.cons x ρ) hbr
      · rw [hSum] at hveLift; dsimp only [liftVal] at hveLift; rw [← hveLift] at hbr
        exact ihr (.cons y ρ) hbr
  | @findM _ a K l _ _ =>
      intro ρ v hv
      obtain ⟨vl, hvl, hmem⟩ := hv
      refine ⟨unliftVal vl, suppE_liftE2EExpr_sub MP l ρ hvl, ?_⟩
      intro x hx
      have hvLift := liftVal_unliftVal (Pt := Pt) (t := .opt a) v
      rw [hx] at hvLift
      dsimp only [liftVal] at hvLift
      have hIn := hmem (liftVal x) hvLift.symm
      have hvlLift := liftVal_unliftVal (Pt := Pt) (t := .list a) vl
      rw [← hvlLift] at hIn
      change liftVal x ∈ ((unliftVal (Pt := Pt) (t := .list a) vl).map liftVal).take K at hIn
      rw [← List.map_take] at hIn
      obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
      have hyx : y = x := by
        have h1 := congrArg (unliftVal (Pt := Pt) (t := a)) hyEq
        rwa [unliftVal_liftVal, unliftVal_liftVal] at h1
      exact hyx ▸ hy
  | sample _ _ | query _ _ | iter _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      intro _ _ _; trivial

theorem pullEnv_eq_of_get {S₀ : Sig} :
    ∀ {Γ Δ : List (Ty S₀)} (f : ∀ {τ}, Var Γ τ → Var Δ τ) (ρ₁ : Env Γ) (ρ₂ : Env Δ),
      (∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) → pullEnv f ρ₂ = ρ₁
  | [], _, _, .nil, _, _ => rfl
  | _ :: _, _, f, .cons _ ρ₁, ρ₂, hf => by
      dsimp only [pullEnv]
      rw [hf .zero, pullEnv_eq_of_get (fun x => f (.succ x)) ρ₁ ρ₂ fun y => hf (.succ y)]
      rfl

theorem suppE_renExpr_catchall {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (f : ∀ {τ}, Var Γ τ → Var Δ τ) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hf : ∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) (v : t.denote)
    (hL : SuppE tbl (renExpr f e) ρ₂ v =
      (if qFree tbl (renExpr f e) then v = (renExpr f e).eval ρ₂ else True))
    (hR : SuppE tbl e ρ₁ v = (if qFree tbl e then v = e.eval ρ₁ else True)) :
    SuppE tbl (renExpr f e) ρ₂ v ↔ SuppE tbl e ρ₁ v := by
  rw [hL, hR, qFree_renExpr tbl e f, renExpr_eval f e ρ₂, pullEnv_eq_of_get f ρ₁ ρ₂ hf]

theorem suppE_renExpr_eq {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) {Δ : List (Ty S₀)}
      (f : ∀ {τ}, Var Γ τ → Var Δ τ) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
      (_ : ∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) (v : t.denote),
      SuppE tbl (renExpr f e) ρ₂ v ↔ SuppE tbl e ρ₁ v
  | _, _, .var x, _, f, _, _, hf, _ => by simp only [renExpr, SuppE, SuppEBy, hf x]
  | _, _, .none, _, _, _, _, _, _ => Iff.rfl
  | _, _, .pair a b, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renExpr, SuppE, SuppEBy]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (suppE_renExpr_eq tbl a f ρ₁ ρ₂ hf _)
          (and_congr (suppE_renExpr_eq tbl b f ρ₁ ρ₂ hf _) Iff.rfl)
  | _, _, .fst a, _, f, ρ₁, ρ₂, hf, _ | _, _, .snd a, _, f, ρ₁, ρ₂, hf, _
  | _, _, .inl a, _, f, ρ₁, ρ₂, hf, _ | _, _, .inr a, _, f, ρ₁, ρ₂, hf, _
  | _, _, .some a, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renExpr, SuppE, SuppEBy]
      exact exists_congr fun _ => and_congr (suppE_renExpr_eq tbl a f ρ₁ ρ₂ hf _) Iff.rfl
  | _, _, .letE a b, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renExpr, SuppE, SuppEBy]
      exact exists_congr fun va => and_congr (suppE_renExpr_eq tbl a f ρ₁ ρ₂ hf va)
        (suppE_renExpr_eq tbl b _ (.cons va ρ₁) (.cons va ρ₂)
          (fun {τ} x => by cases x with | zero => rfl | succ y => exact hf y) _)
  | _, _, .ite c a b, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      refine exists_congr fun vc => and_congr (suppE_renExpr_eq tbl c f ρ₁ ρ₂ hf vc) ?_
      cases vc <;>
        [exact suppE_renExpr_eq tbl b f ρ₁ ρ₂ hf v;
         exact suppE_renExpr_eq tbl a f ρ₁ ρ₂ hf v]
  | _, _, .caseOpt e n s, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | none => exact suppE_renExpr_eq tbl n f ρ₁ ρ₂ hf v
      | some x =>
          exact suppE_renExpr_eq tbl s _ (.cons x ρ₁) (.cons x ρ₂)
            (fun {τ} z => by cases z with | zero => rfl | succ y => exact hf y) v
  | _, _, .caseSum e l r, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | inl x =>
          exact suppE_renExpr_eq tbl l _ (.cons x ρ₁) (.cons x ρ₂)
            (fun {τ} z => by cases z with | zero => rfl | succ y => exact hf y) v
      | inr y =>
          exact suppE_renExpr_eq tbl r _ (.cons y ρ₁) (.cons y ρ₂)
            (fun {τ} z => by cases z with | zero => rfl | succ w => exact hf w) v
  | _, _, .appendL _ a b, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renExpr, SuppE, SuppEBy]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (suppE_renExpr_eq tbl a f ρ₁ ρ₂ hf _)
          (and_congr (suppE_renExpr_eq tbl b f ρ₁ ρ₂ hf _) Iff.rfl)
  | _, _, .op o a, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      have hq : qFree tbl (.op o (renExpr f a)) = qFree tbl (.op o a) := by
        simp only [qFree, qFree_renExpr]
      split_ifs with h1 h2 h2
      · rw [show (Expr.op o (renExpr f a)).eval ρ₂ = (renExpr f (.op o a)).eval ρ₂ from rfl,
          renExpr_eval f (.op o a) ρ₂, pullEnv_eq_of_get f ρ₁ ρ₂ hf]
      · exact absurd (hq.symm.trans h1) h2
      · exact absurd (hq.trans h2) h1
      · exact Iff.rfl
  | _, _, .unit, _, f, ρ₁, ρ₂, hf, v | _, _, .bool _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .nat _, _, f, ρ₁, ρ₂, hf, v | _, _, .nil, _, f, ρ₁, ρ₂, hf, v
  | _, _, .add _ _, _, f, ρ₁, ρ₂, hf, v | _, _, .sub _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .mulK _ _, _, f, ρ₁, ρ₂, hf, v | _, _, .divK _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .modK _ _, _, f, ρ₁, ρ₂, hf, v | _, _, .lt _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .eqN _ _, _, f, ρ₁, ρ₂, hf, v | _, _, .not _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .and _ _, _, f, ρ₁, ρ₂, hf, v | _, _, .cons _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .len _, _, f, ρ₁, ρ₂, hf, v | _, _, .take _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .findB _ _ _, _, f, ρ₁, ρ₂, hf, v | _, _, .anyB _ _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .mapB _ _ _, _, f, ρ₁, ρ₂, hf, v | _, _, .foldrB _ _ _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .tconst _, _, f, ρ₁, ρ₂, hf, v | _, _, .tget _ _, _, f, ρ₁, ρ₂, hf, v
  | _, _, .tset _ _ _, _, f, ρ₁, ρ₂, hf, v =>
      suppE_renExpr_catchall tbl _ f ρ₁ ρ₂ hf v rfl rfl

theorem suppC_renComp_eq {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) {Δ : List (Ty S₀)}
      (f : ∀ {τ}, Var Γ τ → Var Δ τ) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
      (_ : ∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) (v : t.denote),
      SuppC tbl (renComp f c) ρ₂ v ↔ SuppC tbl c ρ₁ v
  | _, _, .ret e, _, f, ρ₁, ρ₂, hf, v => suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf v
  | _, _, .bind c k, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC]
      exact exists_congr fun vc => and_congr (suppC_renComp_eq tbl c f ρ₁ ρ₂ hf vc)
        (suppC_renComp_eq tbl k _ (.cons vc ρ₁) (.cons vc ρ₂)
          (fun {τ} z => by cases z with | zero => rfl | succ y => exact hf y) v)
  | _, _, .ite b c d, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC]
      refine exists_congr fun vb => and_congr (suppE_renExpr_eq tbl b f ρ₁ ρ₂ hf vb) ?_
      cases vb <;>
        [exact suppC_renComp_eq tbl d f ρ₁ ρ₂ hf v;
         exact suppC_renComp_eq tbl c f ρ₁ ρ₂ hf v]
  | _, _, .caseOpt e n s, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | none => exact suppC_renComp_eq tbl n f ρ₁ ρ₂ hf v
      | some x =>
          exact suppC_renComp_eq tbl s _ (.cons x ρ₁) (.cons x ρ₂)
            (fun {τ} z => by cases z with | zero => rfl | succ y => exact hf y) v
  | _, _, .caseSum e l r, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | inl x =>
          exact suppC_renComp_eq tbl l _ (.cons x ρ₁) (.cons x ρ₂)
            (fun {τ} z => by cases z with | zero => rfl | succ y => exact hf y) v
      | inr y =>
          exact suppC_renComp_eq tbl r _ (.cons y ρ₁) (.cons y ρ₂)
            (fun {τ} z => by cases z with | zero => rfl | succ w => exact hf w) v
  | _, _, .findM _ l _, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renComp, SuppC]
      exact exists_congr fun vl => and_congr (suppE_renExpr_eq tbl l f ρ₁ ρ₂ hf vl) Iff.rfl
  | _, _, .sample _ _, _, _, _, _, _, _ | _, _, .query _ _, _, _, _, _, _, _
  | _, _, .iter _ _ _, _, _, _, _, _, _ | _, _, .anyM _ _ _, _, _, _, _, _, _
  | _, _, .mapM _ _ _, _, _, _, _, _, _ | _, _, .consumeFirstM _ _ _ _, _, _, _, _, _, _
  | _, _, .foldM _ _ _ _, _, _, _, _, _, _ => Iff.rfl

theorem suppC_lift1Comp_sub {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (liftTy (Pt := Pt) a))
    (body : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] b)
    (ρ : Env Γ) {v : (liftTy (Pt := Pt) b).denote}
    (hv : SuppC (modelRawTbl ℓ Pt W MP) (lift1Comp argE body) ρ v) :
    ∃ vArg : (liftTy (Pt := Pt) a).denote,
      SuppE (modelRawTbl ℓ Pt W MP) argE ρ vArg ∧
      SuppC2E (Pt := Pt) body (.cons (unliftVal vArg) .nil) (unliftVal v) := by
  dsimp only [lift1Comp, wk1Comp, SuppC] at hv
  obtain ⟨vArg, hvArg, hvBody⟩ := hv
  refine ⟨vArg, hvArg, ?_⟩
  have h1 := (suppC_renComp_eq (modelRawTbl ℓ Pt W MP) (liftSessionComp (Pt := Pt) body) wk1Ren
    (.cons vArg .nil) (.cons vArg ρ)
    (fun {τ} z => by cases z with | zero => rfl | succ y => exact nomatch y) v).mp hvBody
  have hEnv : Env.cons vArg .nil = liftEnv (Pt := Pt) (.cons (unliftVal vArg) .nil) := by
    simp only [liftEnv, liftVal_unliftVal]
  rw [hEnv] at h1
  exact suppC_liftSessionComp_sub MP body (.cons (unliftVal vArg) .nil) h1

theorem lifter_liftE2EOp_eq {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (e2eOps ℓ P C K decT encT).Op) :
    Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EOp (Pt := Pt)
        (P := P) (C := C) (K := K) (decT := decT) (encT := encT) o =
      liftE2EOp (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) o := by
  rcases o with o | cc | c
  · cases o <;> rfl
  · cases cc <;> rfl
  · cases c <;> rfl

theorem lifter_liftE2EExpr_eq {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e =
        liftE2EExpr (Pt := Pt) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o e ihe =>
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr]
      rw [ihe]
      have hop : ∀ (o₁ o₂ : (atomicE2EOps ℓ P C K decT encT).Op) (_ : o₁ = o₂)
          (hd₁ : liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom o) =
            (atomicE2EOps ℓ P C K decT encT).dom o₁)
          (hc₁ : (atomicE2EOps ℓ P C K decT encT).cod o₁ =
            liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).cod o))
          (hd₂ : liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom o) =
            (atomicE2EOps ℓ P C K decT encT).dom o₂)
          (hc₂ : (atomicE2EOps ℓ P C K decT encT).cod o₂ =
            liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).cod o))
          {Γ' : List (Ty (atomicSig ℓ Pt))}
          (x : Expr (atomicE2EOps ℓ P C K decT encT) Γ'
            (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom o))),
          Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy hc₁
            (.op o₁ (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.castExprTy hd₁ x)) =
          castExpr hc₂ (.op o₂ (castExpr hd₂ x)) := by
        rintro o₁ _ rfl hd₁ hc₁ hd₂ hc₂ _ _
        cases Subsingleton.elim hd₁ hd₂
        cases Subsingleton.elim hc₁ hc₂
        rfl
      exact hop _ _ (lifter_liftE2EOp_eq o) _ _ _ _ _
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr, ih]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr, iha,
        ihb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr, iha,
        ihb, ihc]

theorem suppE_appLiftE_sub {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b)
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      Γ (liftTy (Pt := Pt) a))
    (ρ : Env Γ) {v : (liftTy (Pt := Pt) b).denote}
    (hv : SuppE (modelRawTbl ℓ Pt W MP) (appLiftE f argE) ρ v) :
    ∃ vArg : (liftTy (Pt := Pt) a).denote,
      SuppE (modelRawTbl ℓ Pt W MP) argE ρ vArg ∧
      SuppE2E (Pt := Pt) f (.cons (unliftVal vArg) .nil) (unliftVal v) := by
  dsimp only [appLiftE, wk1Expr, SuppE, SuppEBy] at hv
  obtain ⟨vArg, hvArg, hvBody⟩ := hv
  refine ⟨vArg, hvArg, ?_⟩
  rw [lifter_liftE2EExpr_eq] at hvBody
  have h1 := (suppE_renExpr_eq (modelRawTbl ℓ Pt W MP) (liftE2EExpr (Pt := Pt) f) wk1Ren
    (.cons vArg .nil) (.cons vArg ρ)
    (fun {τ} z => by cases z with | zero => rfl | succ y => exact nomatch y) v).mp hvBody
  have hEnv : Env.cons vArg .nil = liftEnv (Pt := Pt) (.cons (unliftVal vArg) .nil) := by
    simp only [liftEnv, liftVal_unliftVal]
  rw [hEnv] at h1
  exact suppE_liftE2EExpr_sub MP f (.cons (unliftVal vArg) .nil) h1

theorem qFree_lift1Expr {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt) {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (liftTy (Pt := Pt) a))
    (body : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b) :
    qFree (modelRawTbl ℓ Pt W MP) (lift1Expr argE body) =
      (qFree (modelRawTbl ℓ Pt W MP) argE && E2EPureExpr body) := by
  dsimp only [lift1Expr, wk1Expr, qFree]
  rw [qFree_renExpr, qFree_liftE2EExpr]

end LiftE2ESupp

/-! ## §3. Subprogram & 4-Phase `PrefixShortKeysInv` Preservation -/

section SharedSuppDefs

theorem unliftVal_list_length {ℓ : ℕ} {Pt : Type} {a : Ty (e2eSig ℓ)}
    (xs : (liftTy (Pt := Pt) (.list a)).denote) :
    (unliftVal (Pt := Pt) (t := .list a) xs).length = xs.length := by
  have h := congrArg List.length (liftVal_unliftVal (Pt := Pt) (t := .list a) xs)
  simpa only [liftVal, List.length_map] using h

@[expose] def E2EKeyLenInv {S : Setup} {ℓ : ℕ} (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.2.1.length ≤ 32) ∧
    (∀ o ∈ st.2.2.2.1, o.2.2.1.length ≤ 32) ∧
    (∀ a ∈ st.2.2.2.2.2.2.2.2.2.2, a.2.length ≤ 32)

@[expose] def E2EKiRespLenInv {S : Setup} {ℓ : ℕ} (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.1.length ≤ 32) ∧
    (∀ s ∈ st.2.2.2.2.1,
      DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.1 ∧
      DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
    (∀ r ∈ st.2.2.2.2.2.1,
      DrKeyLen32 r.2.2.2.2.2.2.2.1 ∧
      DrKeyLen32 r.2.2.2.2.2.2.2.2.1)

@[expose] def E2EHdrShort {ℓ : ℕ}
    (h : (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ)).denote) : Prop :=
  h.1.length ≤ 32 ∧ h.2.1.length ≤ 32 ∧ h.2.2.2.2.2.length ≤ 1568

@[expose] def E2EInitEntryShort {S : Setup} {ℓ : ℕ}
    (ie : (e2eInitiatorEntryTy ℓ S).denote) : Prop :=
  ie.2.2.1.length ≤ 32 ∧ ie.2.2.2.1.length ≤ 32 ∧
  (∀ pk ∈ ie.2.2.2.2.1, pk.length ≤ 32) ∧
  ie.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
  DrKeyLen32 ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  DrKeyLen32 ie.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  E2EHdrShort (ℓ := ℓ) ie.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[expose] def E2ERespEntryShort {S : Setup} {ℓ : ℕ}
    (re : (e2eRespEntryTy ℓ S).denote) : Prop :=
  re.2.1.length ≤ 32 ∧ re.2.2.1.length ≤ 32 ∧
  (∀ pk ∈ re.2.2.2.1, pk.length ≤ 32) ∧
  re.2.2.2.2.1.length ≤ 1568 ∧
  (re.2.2.2.2.2.1.1.length ≤ 32 ∧ re.2.2.2.2.2.1.2.1.length ≤ 32) ∧
  DrKeyLen32 re.2.2.2.2.2.2.2.1 ∧
  DrKeyLen32 re.2.2.2.2.2.2.2.2.1

@[expose] def E2EMirrorShort {S : Setup} {ℓ : ℕ}
    (mb : (e2eMirrorBaseTy S ℓ).denote) : Prop :=
  (∀ e ∈ mb.1, e.2.length ≤ 32) ∧
  (∀ e ∈ mb.2.1, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568) ∧
  (∀ e ∈ mb.2.2.1, e.2.length ≤ 32) ∧
  (∀ e ∈ mb.2.2.2,
    e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
    (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧
    E2EHdrShort (ℓ := ℓ) e.2.2)

@[expose] def E2EInstsHdrShort {S : Setup} {ℓ : ℕ}
    (insts : List (e2eModelInstTy S ℓ).denote) : Prop :=
  ∀ d ∈ insts, E2EHdrShort (ℓ := ℓ) d.2.1

@[expose] def E2EStShort {S : Setup} {ℓ : ℕ}
    (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.2.2.2.1.length ≤ 32) ∧
  (∀ e ∈ st.2.2.1,
    e.2.2.2.1.length ≤ 64 ∧ e.2.2.2.2.1.length ≤ 3168 ∧
    e.2.2.2.2.2.1.length ≤ 1568 ∧ e.2.2.2.2.2.2.1.length ≤ 64) ∧
  (∀ e ∈ st.2.2.2.1, e.2.1.length ≤ 32) ∧
  (∀ ie ∈ st.2.2.2.2.1, E2EInitEntryShort (S := S) (ℓ := ℓ) ie) ∧
  (∀ re ∈ st.2.2.2.2.2.1, E2ERespEntryShort (S := S) (ℓ := ℓ) re) ∧
  (∀ ke ∈ st.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32) ∧
  (∀ ae ∈ st.2.2.2.2.2.2.2.2.2.2, ae.1.length ≤ 32)

@[expose] def E2EDrvShort {S : Setup} {ℓ : ℕ}
    (d : (e2eDrvStateTy S ℓ).denote) : Prop :=
  E2EMirrorShort d.1 ∧ E2EInstsHdrShort d.2.2.2.1 ∧ E2EStShort d.2.2.2.2.2.1

@[expose] def E2EKiRespShort {ℓ : ℕ} :
    (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)).denote → Prop
  | .inl () => True
  | .inr (.inl (ik, s)) => ik.length ≤ 32 ∧ s.length ≤ 32
  | .inr (.inr (.inl pk)) => pk.length ≤ 32
  | .inr (.inr (.inr (.inl (ik, s)))) => ik.length ≤ 32 ∧ s.length ≤ 32
  | .inr (.inr (.inr (.inr (.inl b)))) =>
      b.1.length ≤ 32 ∧ b.2.2.1.length ≤ 32 ∧ b.2.2.2.1.length ≤ 64 ∧
      (∀ opk, b.2.2.2.2.1 = some opk → opk.2.length ≤ 32) ∧
      b.2.2.2.2.2.2.1.length ≤ 1568 ∧ b.2.2.2.2.2.2.2.length ≤ 64
  | .inr (.inr (.inr (.inr (.inr (.inl h))))) => E2EHdrShort h
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, h))))))) => DrKeyLen32 dk ∧ E2EHdrShort h
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyLen32 dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ 32

@[expose] def E2EBndShort {ℓ : ℕ}
    (bnd : (CryptoVerification.E2E.Costed.bundleT (ℓ := ℓ)).denote) : Prop :=
  bnd.1.length ≤ 32 ∧ bnd.2.2.1.length ≤ 32 ∧
  (∀ opk ∈ bnd.2.2.2.2.1, opk.2.length ≤ 32)

@[expose] def E2EBundleShortKQ {S : Setup} {ℓ : ℕ} :
    (CryptoVerification.E2E.Costed.keyIndQT (ℓ := ℓ) S).denote → Prop
  | .inr (.inr (.inr (.inr (.inl (_, (_, bnd)))))) => E2EBndShort bnd
  | .inr (.inr (.inr (.inr (.inr (.inl (_, (_, bnd))))))) => E2EBndShort bnd
  | _ => True

@[expose] def QBundleShort {S : Setup} {ℓ : ℕ} {Pt : Type}
    (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  match q with
  | .inl (.inl kq) =>
      E2EBundleShortKQ (S := S) (ℓ := ℓ)
        (unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) kq)
  | _ => True

theorem drv_unlift_eq_self {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (drvTy S ℓ Pt).denote) :
    unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d = d :=
  unliftVal_eq_of_rfl (Pt := Pt) (t := e2eDrvStateTy S ℓ) rfl d

theorem kq_unlift_eq_self {S : Setup} {ℓ : ℕ} {Pt : Type}
    (kq : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) kq = kq :=
  unliftVal_eq_of_rfl (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) rfl kq

theorem prefixKeyLenInv_iff_unlift {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (drvTy S ℓ Pt).denote) :
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d.2.2.2.2.2.1 ↔
      E2EKeyLenInv (S := S) (ℓ := ℓ)
        (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 := by
  rw [drv_unlift_eq_self]
  rfl

theorem prefixKiRespLenInv_drv_iff_unlift {S : Setup} {ℓ : ℕ} {Pt : Type}
    (d : (drvTy S ℓ Pt).denote) :
    PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d.2.2.2.2.2.1 ↔
      E2EKiRespLenInv (S := S) (ℓ := ℓ)
        (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 := by
  rw [drv_unlift_eq_self]
  rfl

theorem suppE2E_pure_eq {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ t} {ρ : Env Γ} {val : t.denote}
    (h : SuppE2E (Pt := Pt) e ρ val) (hp : E2EPureExpr (Pt := Pt) e = true) :
    val = e.eval ρ :=
  suppE2E_eq_eval_of_pure e ρ hp h

theorem suppE2E_v_eq {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ Δ : List (Ty (e2eSig ℓ))} [Ext Γ Δ] {τ : Ty (e2eSig ℓ)}
    {x : Var Γ τ} {ρ' : Env Δ} {val : τ.denote}
    (h : SuppE2E (Pt := Pt) (v (O := e2eOps ℓ P C K decT encT) (Δ := Δ) x) ρ' val) :
    val = (v (O := e2eOps ℓ P C K decT encT) (Δ := Δ) x).eval ρ' := h

theorem suppE2E_rsE_fst {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    {rE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT}
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {ρ : Env Γ} {out : (CryptoVerification.E2E.Costed.keyIndRT.prod (e2eKeyIndStateTy ℓ S)).denote}
    (h : SuppE2E (Pt := Pt) (rsE rE stE) ρ out) :
    SuppE2E (Pt := Pt) rE ρ out.1 := by
  obtain ⟨_, _, hr, -, rfl⟩ := h
  exact hr

theorem suppE2E_rsE_snd {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    {rE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT}
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {ρ : Env Γ} {out : (CryptoVerification.E2E.Costed.keyIndRT.prod (e2eKeyIndStateTy ℓ S)).denote}
    (h : SuppE2E (Pt := Pt) (rsE rE stE) ρ out) :
    SuppE2E (Pt := Pt) stE ρ out.2 := by
  obtain ⟨_, _, -, hst, rfl⟩ := h
  exact hst

theorem suppE2E_eFind_some_mem {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {K0 : ℕ} {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    {lE : Expr (e2eOps ℓ P C K decT encT) Γ (.list τ)}
    {p : Var (τ :: Γ) τ → Expr (e2eOps ℓ P C K decT encT) (τ :: Γ) .bool}
    {ρ : Env Γ} {x : τ.denote}
    (hve : SuppE2E (Pt := Pt) (eFind K0 lE p) ρ (some x))
    (hpure : E2EPureExpr (Pt := Pt) (eFind K0 lE p) = true) :
    x ∈ lE.eval ρ := by
  have hEq : ((lE.eval ρ).take K0).find? (fun y => (p .zero).eval (.cons y ρ)) = some x :=
    (suppE2E_pure_eq hve hpure).symm
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some hEq)

theorem sBytes32C_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {ρ : Env Γ} {bs : Bytes}
    (hbs : SuppC2E (Pt := Pt)
      (sBytes32C (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀)) ρ bs) :
    bs.length ≤ 32 := by
  unfold sBytes32C bindV at hbs
  obtain ⟨w, -, hret⟩ := hbs
  have hEq := suppE2E_pure_eq hret rfl
  dsimp only [mkStepAPqxdhHooks, e2ePureOp, v, Ext.wk, Ext.refl, Expr.eval, Env.get, e2eOps, Ops.sum,
    e2ePureOps, E2EPureOp.eval] at hEq
  rw [hEq]
  simp [SignalPqxdh.word256ToBytes]

theorem sDrKey96C_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {ρ : Env Γ}
    {dk : (CryptoVerification.E2E.Costed.drKeyT (ℓ := ℓ)).denote}
    (hdk : SuppC2E (Pt := Pt)
      (sDrKey96C (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀)) ρ dk) :
    DrKeyLen32 dk := by
  unfold sDrKey96C bindV at hdk
  obtain ⟨rk, hrk, ck, hck, pk, hpk, hret⟩ := hdk
  have hEq := suppE2E_pure_eq hret rfl
  dsimp only [v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hEq
  rw [hEq]
  exact ⟨sBytes32C_supp_len hrk, sBytes32C_supp_len hck, sBytes32C_supp_len hpk⟩

theorem sKemKeyGenC_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {ρ : Env Γ} {kp : Bytes × Bytes}
    (hkp : SuppC2E (Pt := Pt)
      (sKemKeyGenC (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀)) ρ kp) :
    kp.1.length ≤ 1568 ∧ kp.2.length ≤ 3168 := by
  unfold sKemKeyGenC bindV at hkp
  obtain ⟨_, -, hcall⟩ := hkp
  dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, SuppC2E, SuppE2E, SuppEBy, E2EPureExpr, Bool.false_eq_true,
    ↓reduceIte, E2EOpPostVal] at hcall
  exact hcall

theorem x25519Base_hook_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))}
    {skE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)}
    {ρ : Env Γ} {pk : Bytes}
    (hpk : SuppC2E (Pt := Pt)
      ((mkStepAPqxdhHooks ℓ P C K decT encT I₀).callPrim E2ECryptoOp.x25519Base skE) ρ pk) :
    pk.length ≤ 32 := by
  dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, SuppC2E, SuppE2E, SuppEBy, E2EPureExpr, Bool.false_eq_true,
    ↓reduceIte, E2EOpPostVal] at hpk
  exact hpk

theorem sigSign_hook_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))}
    {argE : Expr (e2eOps ℓ P C K decT encT) Γ _}
    {ρ : Env Γ} {sig : Bytes}
    (hsig : SuppC2E (Pt := Pt)
      ((mkStepAPqxdhHooks ℓ P C K decT encT I₀).callPrim E2ECryptoOp.sigSign argE) ρ sig) :
    sig.length ≤ 64 := by
  dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, SuppC2E, SuppE2E, SuppEBy, E2EPureExpr, Bool.false_eq_true,
    ↓reduceIte, E2EOpPostVal] at hsig
  exact hsig

theorem kemEncaps_hook_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))}
    {argE : Expr (e2eOps ℓ P C K decT encT) Γ _}
    {ρ : Env Γ} {enc? : Option (Bytes × Bytes)}
    (henc : SuppC2E (Pt := Pt)
      ((mkStepAPqxdhHooks ℓ P C K decT encT I₀).callPrim E2ECryptoOp.kemEncaps argE) ρ enc?) :
    ∀ sc, enc? = some sc → sc.1.length ≤ 32 ∧ sc.2.length ≤ 1568 := by
  dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, SuppC2E, SuppE2E, SuppEBy, E2EPureExpr, Bool.false_eq_true,
    ↓reduceIte, E2EOpPostVal] at henc
  exact henc

theorem hkdfDerive96_hook_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))}
    {secE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 192)}
    {ρ : Env Γ} {dk : (CryptoVerification.E2E.Costed.drKeyT (ℓ := ℓ)).denote}
    (hdk : SuppC2E (Pt := Pt)
      ((mkStepAPqxdhHooks ℓ P C K decT encT I₀).callPrim E2ECryptoOp.hkdfDerive96 secE) ρ dk) :
    DrKeyLen32 dk := by
  dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, SuppC2E, SuppE2E, SuppEBy, E2EPureExpr, Bool.false_eq_true,
    ↓reduceIte, E2EOpPostVal] at hdk
  exact hdk

theorem acceptKeysC_supp_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))}
    {ikBSk spkBSk : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)}
    {opkBSk? : Expr (e2eOps ℓ P C K decT encT) Γ (.opt (CryptoVerification.E2E.Costed.PB 32))}
    {pqspkBSk : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 3168)}
    {tp rp : Expr (e2eOps ℓ P C K decT encT) Γ .bool}
    {hdr : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT}
    {ρ : Env Γ} {acc? : Option (CryptoVerification.E2E.Costed.drKeyT (ℓ := ℓ)).denote}
    (hacc : SuppC2E (Pt := Pt)
      (acceptKeysC (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀) ikBSk spkBSk opkBSk? pqspkBSk tp rp hdr)
      ρ acc?) :
    ∀ dk, acc? = some dk → DrKeyLen32 dk := by
  unfold acceptKeysC letV bindV caseOptV at hacc
  obtain ⟨_, -, vc1, -, h1⟩ := hacc
  cases vc1
  · obtain ⟨_, -, vc2, -, h2⟩ := h1
    cases vc2
    · obtain ⟨_, -, vc3, -, h3⟩ := h2
      cases vc3
      · obtain ⟨_, -, vc4, -, h4⟩ := h3
        cases vc4
        · obtain ⟨_, -, vc5, -, h5⟩ := h4
          cases vc5
          · obtain ⟨_, -, vo1, -, h6⟩ := h5
            cases vo1 with
            | none => rw [show acc? = none from h6]; intro _ h; cases h
            | some _ =>
                obtain ⟨vc6, -, h7⟩ := h6
                cases vc6
                · obtain ⟨vc7, -, h8⟩ := h7
                  cases vc7
                  · obtain ⟨_, -, vo2, -, h9⟩ := h8
                    cases vo2 with
                    | none => rw [show acc? = none from h9]; intro _ h; cases h
                    | some _ =>
                        obtain ⟨dk0, hdk0, vd, hvd, hEq⟩ := h9
                        have hdkLen := hkdfDerive96_hook_supp_len hdk0
                        have hvdEq : vd = dk0 := hvd
                        subst hvdEq
                        rw [hEq]
                        intro dk hsome
                        injection hsome with hdkEq
                        exact hdkEq ▸ hdkLen
                  · rw [show acc? = none from h8]; intro _ h; cases h
                · rw [show acc? = none from h7]; intro _ h; cases h
          · rw [show acc? = none from h5]; intro _ h; cases h
        · rw [show acc? = none from h4]; intro _ h; cases h
      · rw [show acc? = none from h3]; intro _ h; cases h
    · rw [show acc? = none from h2]; intro _ h; cases h
  · rw [show acc? = none from h1]; intro _ h; cases h

theorem partnerRandKeyCFuel_supp_len {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    (nFuel : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    {rsE' : Expr (e2eOps ℓ P C K decT encT) Γ (.list (e2eRespEntryTy ℓ S))}
    {sE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eInitiatorEntryTy ℓ S)}
    {ρ : Env Γ} {prk? : Option (CryptoVerification.E2E.Costed.drKeyT (ℓ := ℓ)).denote}
    (hSupp : SuppC2E (Pt := Pt)
      (partnerRandKeyCFuel (S := S)
        (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel rsE' sE) ρ prk?)
    (hrs : ∀ vrs, SuppE2E (Pt := Pt) rsE' ρ vrs →
      ∀ r ∈ vrs, DrKeyLen32 r.2.2.2.2.2.2.2.2.1) :
    ∀ rk, prk? = some rk → DrKeyLen32 rk := by
  unfold partnerRandKeyCFuel letV bindV findMV at hSupp
  obtain ⟨_, ⟨vrs, _, hvrs, -, rfl⟩, found, ⟨vl, hvl, hmem⟩, hret⟩ := hSupp
  have hvlEq : vl = vrs := suppE2E_pure_eq hvl rfl
  subst vl
  have hprkEq := suppE2E_pure_eq hret rfl
  dsimp only [optMapE, eCaseOpt, reRand, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hprkEq
  cases hFound : found with
  | none =>
      rw [hFound] at hprkEq
      rw [hprkEq]
      intro _ h; cases h
  | some r0 =>
      rw [hFound] at hprkEq
      rw [hprkEq]
      intro rk hrk
      injection hrk with hrkEq
      rw [← hrkEq]
      exact hrs vrs hvrs r0 (List.mem_of_mem_take (hmem r0 hFound))

theorem foldr_step_cons_snd_length {α β : Type} (step : α → ℕ × List β → β) :
    ∀ (xs : List α),
      (xs.foldr (fun x (acc : ℕ × List β) => (acc.1 + 1, step x acc :: acc.2)) (0, [])).2.length =
        xs.length
  | [] => rfl
  | _ :: xs => by
      dsimp only [List.foldr, List.length_cons]
      rw [foldr_step_cons_snd_length step xs]

theorem suppE2E_start_listSetE_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (N : ℕ) {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)}
    (l : Expr (e2eOps ℓ P C K decT encT) Γ (.list τ))
    (idx : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (val : Expr (e2eOps ℓ P C K decT encT) Γ τ)
    (ρ : Env Γ) {vOut : (Ty.list τ).denote}
    (hl : E2EPureExpr (Pt := Pt) l = true)
    (hv : SuppE2E (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE N l idx val) ρ vOut) :
    vOut.length = ((l.eval ρ).take N).length := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE eLet at hv
  obtain ⟨_, ⟨vl, _, hvl, -, rfl⟩, hbody⟩ := hv
  rw [suppE2E_eq_eval_of_pure l ρ hl hvl] at hbody
  rw [suppE2E_eq_eval_of_pure _ _ rfl hbody]
  dsimp only [v, Ext.wk, Ext.refl, Ext.step, Expr.v0, Expr.v1, Expr.v2, Expr.eval, Env.get]
  exact foldr_step_cons_snd_length _ ((l.eval ρ).take N)

theorem local_listSetE_eval_len {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (N : ℕ)
    (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (valE : Expr O Γ t) (ρ : Env Γ) :
    ((Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listSetE N lE iE valE).eval ρ).length =
      ((lE.eval ρ).take N).length := by
  unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listSetE
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get]
  exact foldr_step_cons_snd_length _ ((lE.eval ρ).take N)

theorem suppE2E_local_listSetE_len {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (N : ℕ) {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (lE : Expr (e2eOps ℓ P C K decT encT) Γ (.list t))
    (iE : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (valE : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (ρ : Env Γ) {vOut : (Ty.list t).denote}
    (hl : E2EPureExpr (Pt := Pt) lE = true)
    (hv : SuppE2E (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listSetE N lE iE valE) ρ vOut) :
    vOut.length = ((lE.eval ρ).take N).length := by
  unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listSetE at hv
  obtain ⟨_, ⟨vl, _, hvl, -, rfl⟩, vlen, -, hbody⟩ := hv
  rw [suppE2E_eq_eval_of_pure lE ρ hl hvl] at hbody
  rw [suppE2E_eq_eval_of_pure _ _ rfl hbody]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get]
  exact foldr_step_cons_snd_length _ ((lE.eval ρ).take N)

theorem suppE_atomicListSetE_len {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {t : Ty S₀} (N : ℕ)
    (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t)
    (ρ : Env Γ) {vOut : (Ty.list t).denote}
    (hl : qFree tbl lE = true)
    (hv : SuppE tbl (atomicListSetE N lE iE xE) ρ vOut) :
    vOut.length = ((lE.eval ρ).take N).length := by
  unfold atomicListSetE at hv
  obtain ⟨_, ⟨vl, _, hvl, -, rfl⟩, vlen, -, hbody⟩ := hv
  rw [suppE_eq_eval_of_qFree tbl lE ρ hl hvl] at hbody
  rw [suppE_eq_eval_of_qFree tbl _ _ rfl hbody]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get]
  exact foldr_step_cons_snd_length _ ((lE.eval ρ).take N)

theorem bhE2EMirrorE_supp_tail {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ) {d' : (e2eDrvStateTy S ℓ).denote}
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hd' : SuppE2E (Pt := Pt) (bhE2EMirrorE σE kqE krE) ρ d') :
    d'.2.2.2 = (σE.eval ρ).2.2.2 := by
  unfold bhE2EMirrorE eLet at hd'
  obtain ⟨_, ⟨vσ, _, hvσ, -, rfl⟩, _, _, -, ⟨_, _, -, ⟨_, vTail, -, hvTail, rfl⟩, rfl⟩, rfl⟩ := hd'
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at hvTail
  exact suppE2E_eq_eval_of_pure _ _ rfl hvTail

theorem bhBaseMirrorE_pres_short {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    {dsE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eMirrorBaseTy S ℓ)}
    {kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT}
    {ρ : Env Γ} {mb' : (e2eMirrorBaseTy S ℓ).denote}
    (hmb' : SuppE2E (Pt := Pt) (bhBaseMirrorE dsE kqE krE) ρ mb')
    (hdsPure : E2EPureExpr (Pt := Pt) dsE = true)
    (hkqPure : E2EPureExpr (Pt := Pt) kqE = true)
    (hkrPure : E2EPureExpr (Pt := Pt) krE = true)
    (hMir : E2EMirrorShort (dsE.eval ρ))
    (hkqShort : E2EBundleShortKQ (S := S) (ℓ := ℓ) (kqE.eval ρ))
    (hkrShort : E2EKiRespShort (ℓ := ℓ) (krE.eval ρ)) :
    E2EMirrorShort mb' := by
  have hpure : E2EPureExpr (Pt := Pt) (bhBaseMirrorE dsE kqE krE) = true := by
    simp [bhBaseMirrorE, kqInitSend?, kqAsInitPrin?, kqAsGenSPK?, kqAsGenOPK?, kqAsInitiateOPK?,
      kqAsInitiateNoOPK?, kqR1, kqR2, kqR3, kqR4, kqR5, krAsInitPrinResp?, krAsPkResp?,
      krAsBundleResp?, krAsHdrResp?, krR1, krR2, krR3, krR4, krR5, sumLeft?, sumRight?, optSumLeft?,
      optSumRight?, optZipE, optMapE, mbPrins, mbBundles, mbOpks, mbSends, bndSpkB, bndPqB, eLet,
      eCaseOpt, Expr.v0, v, Ext.wk, E2EPureExpr, hdsPure, hkqPure, hkrPure]
  rw [suppE2E_pure_eq hmb' hpure]
  dsimp only [bhBaseMirrorE, eLet, Expr.eval]
  set ds0 := dsE.eval ρ
  set kq0 := kqE.eval ρ
  set kr0 := krE.eval ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [eLet, eCaseOpt, optZipE, kqAsInitPrin?, krAsInitPrinResp?, krR1,
      sumLeft?, sumRight?, optSumLeft?, mbPrins, Expr.v0, v, Ext.wk, Ext.refl, Ext.step,
      Expr.eval, any_env_get_zero, any_env_get_succ]
    rcases kq0 with u | _
    · rcases kr0 with _ | ⟨ik, s⟩ | _
      · exact hMir.1
      · intro e he
        change e ∈ _ :: _ at he
        rcases List.mem_cons.mp he with rfl | heOld
        · exact hkrShort.1
        · exact hMir.1 e heOld
      · exact hMir.1
    · exact hMir.1
  · dsimp only [eLet, eCaseOpt, optZipE, kqAsGenSPK?, kqR1, kqR2, krAsBundleResp?,
      krR1, krR2, krR3, krR4, sumLeft?, sumRight?, optSumLeft?, optSumRight?,
      mbBundles, bndSpkB, bndPqB, Expr.v0, v, Ext.wk, Ext.refl, Ext.step,
      Expr.eval, any_env_get_zero, any_env_get_succ]
    rcases kq0 with _ | (_ | (uj | _))
    · exact hMir.2.1
    · exact hMir.2.1
    · rcases kr0 with _ | _ | _ | _ | b | _
      · exact hMir.2.1
      · exact hMir.2.1
      · exact hMir.2.1
      · exact hMir.2.1
      · intro e he
        change e ∈ _ :: _ at he
        rcases List.mem_cons.mp he with rfl | heOld
        · exact ⟨hkrShort.2.1, hkrShort.2.2.2.2.1⟩
        · exact hMir.2.1 e heOld
      · exact hMir.2.1
    · exact hMir.2.1
  · dsimp only [eLet, eCaseOpt, optZipE, kqAsGenOPK?, kqR1, kqR2, kqR3, krAsPkResp?,
      krR1, krR2, sumLeft?, sumRight?, optSumLeft?, optSumRight?,
      mbOpks, Expr.v0, v, Ext.wk, Ext.refl, Ext.step,
      Expr.eval, any_env_get_zero, any_env_get_succ]
    rcases kq0 with _ | (_ | (_ | (ujo | _)))
    · exact hMir.2.2.1
    · exact hMir.2.2.1
    · exact hMir.2.2.1
    · rcases kr0 with _ | _ | pk | _
      · exact hMir.2.2.1
      · exact hMir.2.2.1
      · intro e he
        change e ∈ _ :: _ at he
        rcases List.mem_cons.mp he with rfl | heOld
        · exact hkrShort
        · exact hMir.2.2.1 e heOld
      · exact hMir.2.2.1
    · exact hMir.2.2.1
  · dsimp only [eLet, eCaseOpt, optZipE, kqInitSend?, kqAsInitiateOPK?, kqAsInitiateNoOPK?,
      kqR1, kqR2, kqR3, kqR4, kqR5, krAsHdrResp?, krR1, krR2, krR3, krR4, krR5,
      sumLeft?, sumRight?, optSumLeft?, optSumRight?, optMapE,
      mbSends, Expr.v0, v, Ext.wk, Ext.refl, Ext.step,
      Expr.eval, any_env_get_zero, any_env_get_succ]
    rcases kq0 with _ | (_ | (_ | (_ | (uib | (uib | _)))))
    · exact hMir.2.2.2
    · exact hMir.2.2.2
    · exact hMir.2.2.2
    · exact hMir.2.2.2
    · rcases kr0 with _ | _ | _ | _ | _ | hdr | _
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · intro e he
        change e ∈ _ :: _ at he
        rcases List.mem_cons.mp he with rfl | heOld
        · exact ⟨hkqShort.1, hkqShort.2.1, hkqShort.2.2, hkrShort⟩
        · exact hMir.2.2.2 e heOld
      · exact hMir.2.2.2
    · rcases kr0 with _ | _ | _ | _ | _ | hdr | _
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · exact hMir.2.2.2
      · intro e he
        change e ∈ _ :: _ at he
        rcases List.mem_cons.mp he with rfl | heOld
        · exact ⟨hkqShort.1, hkqShort.2.1, hkqShort.2.2, hkrShort⟩
        · exact hMir.2.2.2 e heOld
      · exact hMir.2.2.2
    · exact hMir.2.2.2

theorem bhE2EMirrorE_supp_short {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (kqE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S))
    (krE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.keyIndRT)
    (ρ : Env Γ) {d' : (e2eDrvStateTy S ℓ).denote}
    (hd' : SuppE2E (Pt := Pt) (bhE2EMirrorE σE kqE krE) ρ d')
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hkqPure : E2EPureExpr (Pt := Pt) kqE = true)
    (hkrPure : E2EPureExpr (Pt := Pt) krE = true)
    (hMir : E2EMirrorShort (σE.eval ρ).1)
    (hkqShort : E2EBundleShortKQ (S := S) (ℓ := ℓ) (kqE.eval ρ))
    (hkrShort : E2EKiRespShort (ℓ := ℓ) (krE.eval ρ)) :
    E2EMirrorShort d'.1 ∧ d'.2.2.2 = (σE.eval ρ).2.2.2 := by
  unfold bhE2EMirrorE eLet at hd'
  obtain ⟨_, ⟨vσ, _, hvσ, ⟨vkq, vkr, hvkq, hvkr, rfl⟩, rfl⟩,
    vBase, _, hBase, ⟨_, _, -, ⟨_, vTail, -, hvTail, rfl⟩, rfl⟩, rfl⟩ := hd'
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ,
      suppE2E_eq_eval_of_pure kqE ρ hkqPure hvkq,
      suppE2E_eq_eval_of_pure krE ρ hkrPure hvkr] at hBase hvTail
  exact ⟨bhBaseMirrorE_pres_short hBase rfl rfl rfl
      (by dsimp only [drvBase, v, Ext.wk, Ext.refl, Expr.eval, any_env_get_zero]; exact hMir)
      (by dsimp only [v, Ext.wk, Ext.refl, Expr.eval, any_env_get_zero]; exact hkqShort)
      (by dsimp only [v, Ext.wk, Ext.refl, Expr.eval, any_env_get_zero]; exact hkrShort),
    suppE2E_eq_eval_of_pure _ _ rfl hvTail⟩

theorem bhE2EGuardE_supp_some_hdr {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nPrins nBundles nOpks nSends : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    {σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ)}
    {sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S)}
    {ρ : Env Γ} {gHit : _}
    (hg : SuppE2E (Pt := Pt)
      (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE) ρ (some gHit))
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hMir : E2EMirrorShort (σE.eval ρ).1) :
    E2EHdrShort gHit.1 := by
  unfold bhE2EGuardE eLet eCaseOpt at hg
  obtain ⟨_, ⟨vσ, _, hvσ, -, rfl⟩, vc1, -, h1⟩ := hg
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at h1
  cases vc1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨vsbh, hvsbh, h2⟩ := h1
    cases vsbh with
    | none => nomatch h2
    | some sbh =>
        have hsbhMem := suppE2E_eFind_some_mem hvsbh rfl
        dsimp only [mbSends, drvBase, v, Ext.wk, Ext.refl, Expr.eval, any_env_get_zero,
          any_env_get_succ] at hsbhMem
        have hsbhHdr : E2EHdrShort sbh.2.2 := (hMir.2.2.2 sbh hsbhMem).2.2.2
        obtain ⟨vc2, -, h3⟩ := h2
        cases vc2
        · simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨vuj, -, h4⟩ := h3
          cases vuj with
          | none => nomatch h4
          | some _ =>
              obtain ⟨vc3, -, h5⟩ := h4
              cases vc3
              · nomatch h5
              · simp only [↓reduceIte] at h5
                obtain ⟨_, ⟨vhdr, _, hvhdr, -, rfl⟩, hSome⟩ := h5
                cases hSome
                have hvhdrEq : vhdr = sbh.2.2 := suppE2E_pure_eq hvhdr rfl
                rw [hvhdrEq]
                exact hsbhHdr
        · nomatch h3
  · nomatch h1

theorem finishStartSlotE_supp_some_hdr {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto}
    {K : MlKem} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))}
    {guardHitE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod CryptoVerification.E2E.Costed.hdrT
          (.prod CryptoVerification.E2E.Costed.bundleT
            (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
              (CryptoVerification.E2E.Costed.FinT S.N_recv)))))}
    {argsE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod CryptoVerification.E2E.Costed.keyIndRT
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.BV256 (.opt .bool))))}
    {ρ : Env Γ} {slotPair : (e2eModelInstTy S ℓ).denote × (e2eInstMetaTy S ℓ).denote}
    (hs : SuppE2E (Pt := Pt) (finishStartSlotE guardHitE argsE) ρ (some slotPair))
    (hgPure : E2EPureExpr (Pt := Pt) guardHitE = true)
    (hHdr : E2EHdrShort (guardHitE.eval ρ).2.1) :
    E2EHdrShort slotPair.1.2.1 := by
  unfold finishStartSlotE eLet eCaseOpt at hs
  obtain ⟨_, ⟨vgh, _, hvgh, -, rfl⟩, vdk, -, h1⟩ := hs
  rw [suppE2E_eq_eval_of_pure guardHitE ρ hgPure hvgh] at h1
  cases vdk with
  | none => nomatch h1
  | some _ =>
      obtain ⟨vsk, -, h2⟩ := h1
      cases vsk with
      | none => nomatch h2
      | some _ =>
          obtain ⟨_, -, _, ⟨_, _, ⟨_, _, -, ⟨vhdr, _, hvhdr, -, rfl⟩, rfl⟩, -, rfl⟩, hSome⟩ := h2
          cases hSome
          have hvhdrEq : vhdr = (guardHitE.eval ρ).2.1 := suppE2E_pure_eq hvhdr rfl
          rw [hvhdrEq]
          exact hHdr

theorem foldGetStep_e2e_some_mem {α : Type} (idx total : ℕ) :
    ∀ (xs : List α) {y : α},
      (xs.foldr (fun x acc =>
        (acc.1 + 1, if decide (idx + (acc.1 + 1) = total) = true then some x else acc.2))
        (0, none)).2 = some y → y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      dsimp only [List.foldr] at h
      split_ifs at h with hcond
      · injection h with hxy; exact List.mem_cons.2 (Or.inl hxy.symm)
      · exact List.mem_cons.2 (Or.inr (foldGetStep_e2e_some_mem idx total xs h))

theorem foldSetStep_e2e_mem {α : Type} (idx total : ℕ) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x acc =>
        (acc.1 + 1, (if decide (idx + (acc.1 + 1) = total) = true then val else x) :: acc.2))
        (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      dsimp only [List.foldr] at h
      rcases List.mem_cons.1 h with rfl | hy
      · split_ifs <;> [exact Or.inl rfl; exact Or.inr (List.mem_cons_self)]
      · rcases foldSetStep_e2e_mem idx total val xs hy with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

theorem foldGetStep_loc_some_mem {α : Type} (L i : ℕ) :
    ∀ (xs : List α) {y : α},
      (xs.foldr (fun x acc =>
        (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2))
        (0, none)).2 = some y → y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      dsimp only [List.foldr] at h
      split_ifs at h with hcond
      · injection h with hxy; exact List.mem_cons.2 (Or.inl hxy.symm)
      · exact List.mem_cons.2 (Or.inr (foldGetStep_loc_some_mem L i xs h))

theorem foldSetStep_loc_mem {α : Type} (L i : ℕ) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x acc =>
        (acc.1 + 1, (if decide (acc.1 + 1 + i = L) = true then val else x) :: acc.2))
        (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      dsimp only [List.foldr] at h
      rcases List.mem_cons.1 h with rfl | hy
      · split_ifs <;> [exact Or.inl rfl; exact Or.inr (List.mem_cons_self)]
      · rcases foldSetStep_loc_mem L i val xs hy with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

theorem unliftVal_sum_inl_iff {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (s : (liftTy (Pt := Pt) (.sum a b)).denote) (x : (liftTy (Pt := Pt) a).denote) :
    s = .inl x → unliftVal (Pt := Pt) (t := .sum a b) s = .inl (unliftVal (Pt := Pt) (t := a) x) := by
  rintro rfl
  conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) (t := a) x]
  exact unliftVal_liftVal (Pt := Pt) (t := .sum a b) (.inl (unliftVal x))

theorem unliftVal_sum_inr_iff {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (s : (liftTy (Pt := Pt) (.sum a b)).denote) (y : (liftTy (Pt := Pt) b).denote) :
    s = .inr y → unliftVal (Pt := Pt) (t := .sum a b) s = .inr (unliftVal (Pt := Pt) (t := b) y) := by
  rintro rfl
  conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) (t := b) y]
  exact unliftVal_liftVal (Pt := Pt) (t := .sum a b) (.inr (unliftVal y))

theorem drvSetBitHaltedE_supp_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (bE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (ρ : Env Γ) {d : (drvTy S ℓ Pt).denote}
    (hσ : qFree (modelRawTbl ℓ Pt W MP) σE = true)
    (hb : qFree (modelRawTbl ℓ Pt W MP) bE = true)
    (hd : SuppE (modelRawTbl ℓ Pt W MP) (drvSetBitHaltedE σE bE) ρ d) :
    d.1 = (σE.eval ρ).1 ∧
      d.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
      d.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∧
      d.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 := by
  have hqf : qFree (modelRawTbl ℓ Pt W MP) (drvSetBitHaltedE σE bE) = true := by
    unfold drvSetBitHaltedE
    rw [qFree_lift1Expr]
    simp [qFree, hσ, hb, drvSetBitE, E2EPureExpr]
  rw [suppE_eq_eval_of_qFree _ _ ρ hqf hd]
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) .bool
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, bE.eval ρ)
  have hxArg : (Expr.pair σE bE).eval ρ = liftVal (Pt := Pt) (t := argTy) xArg :=
    (liftVal_unliftVal (Pt := Pt) (t := argTy) _).symm
  unfold drvSetBitHaltedE
  rw [lift1Expr_eval (a := argTy) (.pair σE bE) _ ρ xArg hxArg]
  have hx1 : xArg.1 = unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ) :=
    unliftVal_prod_fst (Pt := Pt) (a := e2eDrvStateTy S ℓ) (b := .bool) (σE.eval ρ, bE.eval ρ)
  have hdLift := liftVal_unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)
  unfold drvSetBitE
  dsimp only [Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ]
  rw [hx1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · conv_rhs => rw [← hdLift]
    rfl
  · conv_rhs => rw [← hdLift]
    rfl
  · conv_rhs => rw [← hdLift]
    rfl
  · conv_rhs => rw [← hdLift]
    rfl

theorem drvInstClamps_iff_unlift {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (d : (drvTy S ℓ Pt).denote) :
    DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst d ↔
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.1.length ≤ nInst + 1 ∧
        (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.1.length ≤ nInst + 1 := by
  rw [drv_unlift_eq_self]
  rfl

private theorem bundle32OkPureE_true_imp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (h : (bundle32OkPureE ℓ Pt bE).eval ρ = true) :
    E2EBndShort (ℓ := ℓ) (bE.eval ρ) := by
  unfold bundle32OkPureE pbytesLen32PureOp at h
  dsimp only [Expr.eval, any_env_get_zero, atomicPureOps, AtomicPureOp.eval] at h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
  refine ⟨(of_decide_eq_true h1).le, (of_decide_eq_true h2).le, ?_⟩
  intro opk hopk
  rw [Option.mem_def] at hopk
  rw [hopk] at h3
  exact (of_decide_eq_true h3).le

theorem qBundleShort_of_guard_true {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {σ : Ty (atomicSig ℓ Pt)} (s : σ.denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote)
    (h : (qEncBundle32OkPureE S ℓ Pt (σ := σ)).eval (.cons s (.cons q .nil)) = true) :
    QBundleShort (S := S) (ℓ := ℓ) (Pt := Pt) q := by
  rcases q with (kq | _) | _
  · dsimp only [QBundleShort]
    rw [kq_unlift_eq_self]
    rcases kq with _ | _ | _ | _ | uib | uib | _ <;> first | trivial |
      exact bundle32OkPureE_true_imp (ℓ := ℓ) (Pt := Pt) (.snd (.snd (.var .zero))) _ h
  · trivial
  · trivial

private theorem encode_small_nat_le {v : ℕ} (hv : v ≤ 16) :
    (BitCodec.encode v).length ≤ 12 := by
  have hb : bits v ≤ 5 := by
    have h1 := bits_mono (show v ≤ 2 ^ 4 by omega)
    rw [bits_two_pow] at h1
    exact h1
  have hl := natToBits_length_le_bits v
  rw [encode_nat_len]
  omega

private theorem encode_uint32_len (x : UInt32) :
    (BitCodec.encode x).length = 32 := by
  change (List.ofFn fun (i : Fin 32) => x.toBitVec.getLsbD i.val).length = 32
  exact List.length_ofFn

private theorem encode_opt_uint32_le (o : Option UInt32) :
    (BitCodec.encode o).length ≤ 33 := by
  rcases o with _ | x
  · change ([false] : List Bool).length ≤ 33; decide
  · change (true :: BitCodec.encode x).length ≤ 33
    simp only [List.length_cons, encode_uint32_len]; decide

private theorem encode_opt_opk_le (o : Option (UInt32 × List UInt8))
    (ho : ∀ opk, o = some opk → opk.2.length ≤ 32) :
    (BitCodec.encode o).length ≤ 322 := by
  rcases o with _ | ⟨oid, opk⟩
  · change ([false] : List Bool).length ≤ 322; decide
  · have hopk : opk.length ≤ 32 := ho (oid, opk) rfl
    have h1 := encode_uint32_len oid
    have h2 := bytes_encode_length opk
    change (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length ≤ 322
    simp only [List.length_cons, List.length_append]; omega

private theorem encode_drKeyOfV_le {ℓ : ℕ} {Pt : Type}
    {dk : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote} (hdk : DrKeyLen32 dk) :
    (BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) dk)).length ≤ 867 := by
  rcases dk with ⟨k1, k2, k3⟩
  obtain ⟨h1, h2, h3⟩ := hdk
  dsimp only at h1 h2 h3
  have e1 := bytes_encode_length k1; have e2 := bytes_encode_length k2; have e3 := bytes_encode_length k3
  change (BitCodec.encode k1 ++ BitCodec.encode k2 ++ BitCodec.encode k3).length ≤ 867
  simp only [List.length_append]; omega

private theorem encode_hdrOfV_le {ℓ : ℕ} {Pt : Type}
    {h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote}
    (h1 : h.1.length ≤ 32) (h2 : h.2.1.length ≤ 32) (h6 : h.2.2.2.2.2.length ≤ 1568) :
    (BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) h)).length ≤ 14788 := by
  rcases h with ⟨ikA, ekA, spkId, opkId?, pqId, kemCt⟩
  dsimp only at h1 h2 h6
  have e1 := bytes_encode_length ikA; have e2 := bytes_encode_length ekA
  have e3 := encode_uint32_len spkId; have e4 := encode_opt_uint32_le opkId?
  have e5 := encode_uint32_len pqId; have e6 := bytes_encode_length kemCt
  change (BitCodec.encode ikA ++ BitCodec.encode ekA ++ BitCodec.encode spkId ++
    BitCodec.encode opkId? ++ BitCodec.encode pqId ++ BitCodec.encode kemCt).length ≤ 14788
  simp only [List.length_append]; omega

private theorem encode_bundleOfV_le {ℓ : ℕ} {Pt : Type}
    {b : (bundleT (ℓ := ℓ) (Pt := Pt)).denote}
    (h1 : b.1.length ≤ 32) (h3 : b.2.2.1.length ≤ 32) (h4 : b.2.2.2.1.length ≤ 64)
    (h5 : ∀ opk, b.2.2.2.2.1 = some opk → opk.2.length ≤ 32)
    (h7 : b.2.2.2.2.2.2.1.length ≤ 1568) (h8 : b.2.2.2.2.2.2.2.length ≤ 64) :
    (BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) b)).length ≤ 16232 := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opk?, pqId, pqB, pqSig⟩
  dsimp only at h1 h3 h4 h7 h8
  have e1 := bytes_encode_length ikB; have e2 := encode_uint32_len spkId
  have e3 := bytes_encode_length spkB; have e4 := bytes_encode_length spkSig
  have e5 := encode_opt_opk_le opk? h5; have e6 := encode_uint32_len pqId
  have e7 := bytes_encode_length pqB; have e8 := bytes_encode_length pqSig
  change (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++
    BitCodec.encode spkSig ++ BitCodec.encode opk? ++ BitCodec.encode pqId ++
    BitCodec.encode pqB ++ BitCodec.encode pqSig).length ≤ 16232
  simp only [List.length_append]; omega

theorem encode_keyIndRdec_liftVal_le {ℓ : ℕ} {Pt : Type}
    {kr0 : (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)).denote}
    (hShort : E2EKiRespShort kr0) :
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt)
      (liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)) kr0))).length ≤
      2 ^ 17 := by
  rcases kr0 with ⟨⟩ | ⟨ik, s⟩ | pk | ⟨ik, s⟩ | b | h | ⟨dk, h⟩ | ⟨⟩ | dk | dh | sk
  · have ht := encode_small_nat_le (v := 0) (by decide)
    change (BitCodec.encode (0 : ℕ)).length ≤ 2 ^ 17; omega
  · obtain ⟨hik, hs⟩ := hShort
    have ht := encode_small_nat_le (v := 1) (by decide)
    have e1 := bytes_encode_length ik; have e2 := bytes_encode_length s
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length ≤ 2 ^ 17
    simp only [List.length_append]; omega
  · have lpk : List.length pk ≤ 32 := hShort
    have ht := encode_small_nat_le (v := 2) (by decide)
    have e1 := bytes_encode_length pk
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ 2 ^ 17
    simp only [List.length_append]; omega
  · obtain ⟨hik, hs⟩ := hShort
    have ht := encode_small_nat_le (v := 3) (by decide)
    have e1 := bytes_encode_length ik; have e2 := bytes_encode_length s
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length ≤ 2 ^ 17
    simp only [List.length_append]; omega
  · rcases b with ⟨ikB, spkId, spkB, spkSig, opk?, pqId, pqB, pqSig⟩
    obtain ⟨h1, h3, h4, h5, h7, h8⟩ := hShort
    have ht := encode_small_nat_le (v := 4) (by decide)
    rcases opk? with _ | ⟨oid, opk⟩
    · have hb := encode_bundleOfV_le (ℓ := ℓ) (Pt := Pt)
        (b := (ikB, (spkId, (spkB, (spkSig, (none, (pqId, (pqB, pqSig))))))))
        h1 h3 h4 (fun _ h => by cases h) h7 h8
      change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt)
        (ikB, (spkId, (spkB, (spkSig, (none, (pqId, (pqB, pqSig))))))))).length ≤ 2 ^ 17
      rw [List.length_append]; omega
    · have hb := encode_bundleOfV_le (ℓ := ℓ) (Pt := Pt)
        (b := (ikB, (spkId, (spkB, (spkSig, (some (oid, opk), (pqId, (pqB, pqSig))))))))
        h1 h3 h4 h5 h7 h8
      change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt)
        (ikB, (spkId, (spkB, (spkSig, (some (oid, opk), (pqId, (pqB, pqSig))))))))).length ≤ 2 ^ 17
      rw [List.length_append]; omega
  · rcases h with ⟨ikA, ekA, spkId, opkId?, pqId, kemCt⟩
    obtain ⟨h1, h2, h6⟩ := hShort
    have ht := encode_small_nat_le (v := 5) (by decide)
    rcases opkId? with _ | oid
    · have hh := encode_hdrOfV_le (ℓ := ℓ) (Pt := Pt)
        (h := (ikA, (ekA, (spkId, (none, (pqId, kemCt)))))) h1 h2 h6
      change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt)
        (ikA, (ekA, (spkId, (none, (pqId, kemCt))))))).length ≤ 2 ^ 17
      rw [List.length_append]; omega
    · have hh := encode_hdrOfV_le (ℓ := ℓ) (Pt := Pt)
        (h := (ikA, (ekA, (spkId, (some oid, (pqId, kemCt)))))) h1 h2 h6
      change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt)
        (ikA, (ekA, (spkId, (some oid, (pqId, kemCt))))))).length ≤ 2 ^ 17
      rw [List.length_append]; omega
  · rcases dk with ⟨k1, k2, k3⟩
    rcases h with ⟨ikA, ekA, spkId, opkId?, pqId, kemCt⟩
    obtain ⟨hdk, h1, h2, h6⟩ := hShort
    have ht := encode_small_nat_le (v := 6) (by decide)
    have hdkL := encode_drKeyOfV_le (ℓ := ℓ) (Pt := Pt) (dk := (k1, (k2, k3))) hdk
    rcases opkId? with _ | oid
    · have hh := encode_hdrOfV_le (ℓ := ℓ) (Pt := Pt)
        (h := (ikA, (ekA, (spkId, (none, (pqId, kemCt)))))) h1 h2 h6
      change (BitCodec.encode (6 : ℕ) ++
        BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) (k1, (k2, k3))) ++
        BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt)
          (ikA, (ekA, (spkId, (none, (pqId, kemCt))))))).length ≤ 2 ^ 17
      simp only [List.length_append]; omega
    · have hh := encode_hdrOfV_le (ℓ := ℓ) (Pt := Pt)
        (h := (ikA, (ekA, (spkId, (some oid, (pqId, kemCt)))))) h1 h2 h6
      change (BitCodec.encode (6 : ℕ) ++
        BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) (k1, (k2, k3))) ++
        BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt)
          (ikA, (ekA, (spkId, (some oid, (pqId, kemCt))))))).length ≤ 2 ^ 17
      simp only [List.length_append]; omega
  · have ht := encode_small_nat_le (v := 7) (by decide)
    change (BitCodec.encode (7 : ℕ)).length ≤ 2 ^ 17; omega
  · rcases dk with ⟨k1, k2, k3⟩
    have ht := encode_small_nat_le (v := 8) (by decide)
    have hdkL := encode_drKeyOfV_le (ℓ := ℓ) (Pt := Pt) (dk := (k1, (k2, k3))) hShort
    change (BitCodec.encode (8 : ℕ) ++
      BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) (k1, (k2, k3)))).length ≤ 2 ^ 17
    rw [List.length_append]; omega
  · exact False.elim hShort
  · have lsk : List.length sk ≤ 32 := hShort
    have ht := encode_small_nat_le (v := 10) (by decide)
    have e1 := bytes_encode_length sk
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ 2 ^ 17
    simp only [List.length_append]; omega

private theorem of_false_eq_not {b : Bool} (h : false = !b) : b = true := by
  cases b
  · cases h
  · rfl

private theorem forall_mem_snd_ite_cons {α : Type} (c : Bool) (x : α) (xs : List α)
    (P : α → Prop) (hx : P x) (hxs : ∀ y ∈ xs, P y) :
    ∀ y ∈ (if c = true then (false, xs) else (true, x :: xs)).2, P y := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hyOld
    · exact hx
    · exact hxs y hyOld
  · exact hxs

theorem suppC_congr_comp {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T}
    {tbl : OpQTbl O T'} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c₁ c₂ : Comp O I Γ t} {ρ : Env Γ} {v : t.denote}
    (hc : c₁ = c₂) (h : SuppC tbl c₁ ρ v) : SuppC tbl c₂ ρ v :=
  hc ▸ h

end SharedSuppDefs

/-! ## §4. Unified Single-Pass PQXDH 13-Branch Walk (`E2EStStepDelta`) -/

section PqxdhDeltaWalk

/-- Unified step-preservation predicate for a PQXDH branch transitioning `st ↦ st'` with
response `kr` under optional query-bundle shortness `kqShort`. Covers `E2EKeyLenInv`,
`E2EKiRespLenInv` + `E2EKiRespShort`, and `E2EStShort` in a single traversal. -/
@[expose] def E2EStStepDelta {S : Setup} {ℓ : ℕ}
    (st st' : (e2eKeyIndStateTy ℓ S).denote)
    (kr : (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)).denote)
    (kqShort : Prop) : Prop :=
  (E2EKeyLenInv st → E2EKeyLenInv st') ∧
  (E2EKiRespLenInv st → E2EKiRespLenInv st') ∧
  (E2EKeyLenInv st → E2EKiRespLenInv st → E2EKiRespShort kr) ∧
  (kqShort → E2EKeyLenInv st → E2EKiRespLenInv st → E2EStShort st → E2EStShort st')

variable {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
  {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
  {Γ : List (Ty (e2eSig ℓ))}

private theorem e2eStStepDelta_noop {st : (e2eKeyIndStateTy ℓ S).denote} {kqShort : Prop} :
    E2EStStepDelta st st (.inl ()) kqShort :=
  ⟨id, id, fun _ _ => trivial, fun _ _ _ hSt => hSt⟩

private theorem suppE2E_rsE_none_delta {Δ : List (Ty (e2eSig ℓ))} [Ext Γ Δ]
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)} {ρ' : Env Δ} {out : _}
    {st0 : (e2eKeyIndStateTy ℓ S).denote} {kqShort : Prop}
    (h : SuppE2E (Pt := Pt)
      (rsE (rNoneE (O := e2eOps ℓ P C K decT encT)) (v (O := e2eOps ℓ P C K decT encT) stV))
      ρ' out)
    (hEq : (v (O := e2eOps ℓ P C K decT encT) stV).eval ρ' = st0) :
    E2EStStepDelta st0 out.2 out.1 kqShort := by
  have hr : out.1 = .inl () := suppE2E_pure_eq (suppE2E_rsE_fst h) rfl
  have hst : out.2 = st0 := (suppE2E_v_eq (suppE2E_rsE_snd h)).trans hEq
  rw [hr, hst]
  exact e2eStStepDelta_noop

-- Exact-field setter characterizations (shared across all 3 invariants!)

private theorem suppE2E_setPrinE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {psE : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setPrinE stE psE) ρ st') :
    ∃ vst vps, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) psE ρ vps ∧
      st' = (vst.1, vps, vst.2.2) := by
  unfold setPrinE eLet at h
  obtain ⟨_, ⟨vst, vps, hvst, hvps, rfl⟩, hbody⟩ := h
  exact ⟨vst, vps, hvst, hvps, suppE2E_pure_eq hbody rfl⟩

private theorem suppE2E_setSpkE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {bsE : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setSpkE stE bsE) ρ st') :
    ∃ vst vbs, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) bsE ρ vbs ∧
      st' = (vst.1, vst.2.1, vbs, vst.2.2.2) := by
  unfold setSpkE eLet at h
  obtain ⟨_, ⟨vst, vbs, hvst, hvbs, rfl⟩, hbody⟩ := h
  exact ⟨vst, vbs, hvst, hvbs, suppE2E_pure_eq hbody rfl⟩

private theorem suppE2E_setOpkE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {osE : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setOpkE stE osE) ρ st') :
    ∃ vst vos, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) osE ρ vos ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vos, vst.2.2.2.2) := by
  unfold setOpkE eLet at h
  obtain ⟨_, ⟨vst, vos, hvst, hvos, rfl⟩, hbody⟩ := h
  exact ⟨vst, vos, hvst, hvos, suppE2E_pure_eq hbody rfl⟩

private theorem suppE2E_setSessE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {ssE : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setSessE stE ssE) ρ st') :
    ∃ vst vss, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) ssE ρ vss ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vss, vst.2.2.2.2.2) := by
  unfold setSessE eLet at h
  obtain ⟨_, ⟨vst, vss, hvst, hvss, rfl⟩, hbody⟩ := h
  exact ⟨vst, vss, hvst, hvss, suppE2E_pure_eq hbody rfl⟩

private theorem suppE2E_setRespE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {rsE' : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setRespE stE rsE') ρ st') :
    ∃ vst vrs, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) rsE' ρ vrs ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vst.2.2.2.2.1, vrs, vst.2.2.2.2.2.2) := by
  unfold setRespE eLet at h
  obtain ⟨_, ⟨vst, vrs, hvst, hvrs, rfl⟩, hbody⟩ := h
  exact ⟨vst, vrs, hvst, hvrs, suppE2E_pure_eq hbody rfl⟩

private theorem suppE2E_setAdvE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {akE : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setAdvE stE akE) ρ st') :
    ∃ vst vak, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) akE ρ vak ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vst.2.2.2.2.1, vst.2.2.2.2.2.1,
        vst.2.2.2.2.2.2.1, vst.2.2.2.2.2.2.2.1, vst.2.2.2.2.2.2.2.2.1,
        vst.2.2.2.2.2.2.2.2.2.1, vak) := by
  unfold setAdvE eLet at h
  obtain ⟨_, ⟨vst, vak, hvst, hvak, rfl⟩, hbody⟩ := h
  exact ⟨vst, vak, hvst, hvak, suppE2E_pure_eq hbody rfl⟩

private theorem suppE2E_setAcceptOpkE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {osE usedE seenE : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setAcceptOpkE stE osE usedE seenE) ρ st') :
    ∃ vst vos vused vseen,
      SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) osE ρ vos ∧
      SuppE2E (Pt := Pt) seenE ρ vseen ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vos, vst.2.2.2.2.1, vst.2.2.2.2.2.1,
        vused, vst.2.2.2.2.2.2.2.1, vseen, vst.2.2.2.2.2.2.2.2.2) := by
  unfold setAcceptOpkE eLet at h
  obtain ⟨_, ⟨vst, _, hvst, ⟨vos, _, hvos, ⟨vused, vseen, -, hvseen, rfl⟩, rfl⟩, rfl⟩, hbody⟩ := h
  exact ⟨vst, vos, vused, vseen, hvst, hvos, hvseen, suppE2E_pure_eq hbody rfl⟩

private theorem suppE2E_setAcceptNoOpkE_eq
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {usedE seenE : _} {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (h : SuppE2E (Pt := Pt) (setAcceptNoOpkE stE usedE seenE) ρ st') :
    ∃ vst vused vseen,
      SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) seenE ρ vseen ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vst.2.2.2.2.1, vst.2.2.2.2.2.1,
        vst.2.2.2.2.2.2.1, vused, vseen, vst.2.2.2.2.2.2.2.2.2) := by
  unfold setAcceptNoOpkE eLet at h
  obtain ⟨_, ⟨vst, _, hvst, ⟨vused, vseen, -, hvseen, rfl⟩, rfl⟩, hbody⟩ := h
  exact ⟨vst, vused, vseen, hvst, hvseen, suppE2E_pure_eq hbody rfl⟩

private theorem recordRespCFuel_supp_eq (nFuel : ℕ)
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {rE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eRespEntryTy ℓ S)}
    {ρ : Env Γ} {st' : (e2eKeyIndStateTy ℓ S).denote}
    (hSupp : SuppC2E (Pt := Pt)
      (recordRespCFuel (S := S)
        (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
        (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stE rE) ρ st') :
    ∃ vst vr rk,
      SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) rE ρ vr ∧
      ((∀ s ∈ vst.2.2.2.2.1, DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) → DrKeyLen32 rk) ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vst.2.2.2.2.1,
        (vr.1, vr.2.1, vr.2.2.1, vr.2.2.2.1, vr.2.2.2.2.1, vr.2.2.2.2.2.1,
         vr.2.2.2.2.2.2.1, vr.2.2.2.2.2.2.2.1, rk, vr.2.2.2.2.2.2.2.2.2.1,
         vr.2.2.2.2.2.2.2.2.2.2) :: vst.2.2.2.2.2.1,
        vst.2.2.2.2.2.2) := by
  unfold recordRespCFuel letV bindV caseOptV findMV at hSupp
  obtain ⟨_, ⟨vst, vr, hvst, hvr, rfl⟩, found, ⟨vl, hvl, hmem⟩, rk, ⟨vf, hvf, hcopt⟩, hret⟩ := hSupp
  have hvlEq : vl = vst.2.2.2.2.1 := suppE2E_pure_eq hvl rfl
  have hvfEq : vf = found := suppE2E_v_eq hvf
  subst vf
  have hrk : (∀ s ∈ vst.2.2.2.2.1, DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) → DrKeyLen32 rk := by
    intro hKiSess
    cases hFound : found with
    | none =>
        rw [hFound] at hcopt
        exact sDrKey96C_supp_len hcopt
    | some s0 =>
        rw [hFound] at hcopt
        have hrkEq : rk = s0.2.2.2.2.2.2.2.2.2.2.2.2.1 := suppE2E_pure_eq hcopt rfl
        rw [hrkEq]
        exact hKiSess s0 (List.mem_of_mem_take (hvlEq ▸ hmem s0 hFound))
  obtain ⟨vst', vrs, hvst', hvrs, hstEq⟩ := suppE2E_setRespE_eq hret
  obtain ⟨_, hvp, rfl⟩ := hvst'
  have hvpEq := suppE2E_v_eq hvp
  simp only [eval_v_cons, eval_v_refl] at hvpEq
  have hvrsEq := suppE2E_pure_eq hvrs rfl
  dsimp only [reSetRandE, reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal, reTested, reRev,
    stResp, eLet, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hvrsEq
  refine ⟨vst, vr, rk, hvst, hvr, hrk, ?_⟩
  rw [hstEq, hvpEq, hvrsEq]
  rfl

private theorem initPrin1KeyBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (initPrin1KeyBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold initPrin1KeyBFuel letV bindV at hout
  obtain ⟨_, -, vc, -, hite⟩ := hout
  cases vc
  · obtain ⟨sk, hsk, pk, hpk, hret⟩ := hite
    have hskLen := sBytes32C_supp_len hsk
    have hpkLen := x25519Base_hook_supp_len hpk
    have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
    dsimp only [rInitPrinE, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrEq
    obtain ⟨vst, vps, hvst, hvps, hstEq⟩ := suppE2E_setPrinE_eq (suppE2E_rsE_snd hret)
    have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
    have hvpsEq := suppE2E_pure_eq hvps rfl
    dsimp only [stPrin, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hvpsEq
    rw [hrEq, hstEq, hvstEq, hvpsEq]
    refine ⟨fun hKey => ⟨fun e he => ?_, hKey.2⟩,
      fun hKi => ⟨fun e he => ?_, hKi.2⟩,
      fun _ _ => ⟨hpkLen, hpkLen⟩,
      fun _ _ _ hSt => ⟨fun e he => ?_, hSt.2⟩⟩
    · rcases List.mem_cons.mp he with rfl | heOld; exact hpkLen; exact hKey.1 e heOld
    · rcases List.mem_cons.mp he with rfl | heOld; exact ⟨hskLen, hskLen⟩; exact hKi.1 e heOld
    · rcases List.mem_cons.mp he with rfl | heOld; exact hpkLen; exact hSt.1 e heOld
  · exact suppE2E_rsE_none_delta hite (by simp only [eval_v_cons, eval_v_refl])

private theorem corruptBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (corruptBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold corruptBFuel letV caseOptV at hout
  obtain ⟨_, -, vopt, hvopt, hcopt⟩ := hout
  cases vopt with
  | none => exact suppE2E_rsE_none_delta hcopt (by simp only [eval_v_cons, eval_v_refl])
  | some found =>
      have hfMem0 := suppE2E_eFind_some_mem hvopt rfl
      dsimp only [stPrin, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hfMem0
      have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hcopt) rfl
      dsimp only [rCorrE, peSec0, peSecSign, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrEq
      obtain ⟨vst, vps, hvst, hvps, hstEq⟩ := suppE2E_setPrinE_eq (suppE2E_rsE_snd hcopt)
      have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
      have hvpsEq := suppE2E_pure_eq hvps rfl
      have hMapPres : ∀ (Q : _ → Prop), (∀ p0 ∈ (ρ.get stV).2.1, Q p0) →
          (∀ p0, Q p0 → Q (p0.1, p0.2.1, p0.2.2.1, p0.2.2.2.1, p0.2.2.2.2.1, true)) →
          ∀ e ∈ vps, Q e := by
        intro Q hQ hSet e he
        rw [hvpsEq] at he
        dsimp only [eMap, peSetCorrE, peSec0, peIkPk, peSecSign, peSignPk, eLet, stPrin, Expr.eval] at he
        simp only [eval_v_cons, eval_v_refl, env_get_zero] at he
        obtain ⟨p0, hp0Take, hp0Eq⟩ := List.mem_map.mp he
        have hp0 := hQ p0 (List.mem_of_mem_take hp0Take)
        split_ifs at hp0Eq
        · subst hp0Eq; exact hSet p0 hp0
        · subst hp0Eq; exact hp0
      rw [hrEq, hstEq, hvstEq]
      exact ⟨fun hKey => ⟨hMapPres _ hKey.1 (fun _ h => h), hKey.2⟩,
        fun hKi => ⟨hMapPres _ hKi.1 (fun _ h => h), hKi.2⟩,
        fun _ hKi => hKi.1 found hfMem0,
        fun _ _ _ hSt => ⟨hMapPres _ hSt.1 (fun _ h => h), hSt.2⟩⟩

private theorem genSpkBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (genSpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE jE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold genSpkBFuel letV caseOptV bindV at hout
  obtain ⟨_, -, vc, -, hite⟩ := hout
  cases vc
  · obtain ⟨vopt, hvopt, hcopt⟩ := hite
    cases vopt with
    | none => exact suppE2E_rsE_none_delta hcopt (by simp only [eval_v_cons, eval_v_refl])
    | some uFound =>
        have huMem := suppE2E_eFind_some_mem hvopt rfl
        dsimp only [stPrin, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at huMem
        obtain ⟨spkSk, hspkSk, spkPk, hspkPk, _, -, spkSig, hspkSig,
          pqKp, hpqKp, _, -, pqSig, hpqSig, hret⟩ := hcopt
        have hskLen := sBytes32C_supp_len hspkSk
        have hpkLen := x25519Base_hook_supp_len hspkPk
        have hsig1Len := sigSign_hook_supp_len hspkSig
        obtain ⟨hpqPkLen, hpqSkLen⟩ := sKemKeyGenC_supp_len hpqKp
        have hsig2Len := sigSign_hook_supp_len hpqSig
        have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
        dsimp only [rBundleE, peIkPk, mkStepAPqxdhHooks, e2ePureOp, eLet, v, Ext.wk, Ext.refl,
          Ext.step, Expr.eval, Env.get] at hrEq
        obtain ⟨vst, vbs, hvst, hvbs, hstEq⟩ := suppE2E_setSpkE_eq (suppE2E_rsE_snd hret)
        have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
        have hvbsEq := suppE2E_pure_eq hvbs rfl
        dsimp only [stSpk, Expr.eval] at hvbsEq
        simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvbsEq
        rw [hrEq, hstEq, hvstEq, hvbsEq]
        refine ⟨fun hKey => ⟨hKey.1, fun b hb => ?_, hKey.2.2⟩,
          fun hKi => ⟨hKi.1, fun b hb => ?_, hKi.2.2⟩,
          fun hKey _ => ⟨hKey.1 uFound huMem, hpkLen, hsig1Len,
            fun _ h => Bool.noConfusion (congrArg Option.isSome h), hpqPkLen, hsig2Len⟩,
          fun _ _ _ hSt => ⟨hSt.1, fun b hb => ?_, hSt.2.2⟩⟩
        · rcases List.mem_cons.mp hb with rfl | hbOld; exact hpkLen; exact hKey.2.1 b hbOld
        · rcases List.mem_cons.mp hb with rfl | hbOld; exact hskLen; exact hKi.2.1 b hbOld
        · rcases List.mem_cons.mp hb with rfl | hbOld
          · exact ⟨hsig1Len, hpqSkLen, hpqPkLen, hsig2Len⟩
          · exact hSt.2.1 b hbOld
  · exact suppE2E_rsE_none_delta hite (by simp only [eval_v_cons, eval_v_refl])

private theorem genOpkBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {oE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_opk)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (genOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE jE oE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold genOpkBFuel letV bindV at hout
  obtain ⟨_, -, vc, -, hite⟩ := hout
  cases vc
  · obtain ⟨opkSk, hopkSk, opkPk, hopkPk, hret⟩ := hite
    have hskLen := sBytes32C_supp_len hopkSk
    have hpkLen := x25519Base_hook_supp_len hopkPk
    have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
    dsimp only [rPkE, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrEq
    obtain ⟨vst, vos, hvst, hvos, hstEq⟩ := suppE2E_setOpkE_eq (suppE2E_rsE_snd hret)
    have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
    have hvosEq := suppE2E_pure_eq hvos rfl
    dsimp only [stOpk, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hvosEq
    rw [hrEq, hstEq, hvstEq, hvosEq]
    refine ⟨fun hKey => ⟨hKey.1, hKey.2.1, fun o ho => ?_, hKey.2.2.2⟩,
      id, fun _ _ => hpkLen,
      fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, fun o ho => ?_, hSt.2.2.2⟩⟩
    · rcases List.mem_cons.mp ho with rfl | hoOld; exact hpkLen; exact hKey.2.2.1 o hoOld
    · rcases List.mem_cons.mp ho with rfl | hoOld; exact hskLen; exact hSt.2.2.1 o hoOld
  · exact suppE2E_rsE_none_delta hite (by simp only [eval_v_cons, eval_v_refl])

private theorem initiateCFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S)}
    {uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {bndE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.bundleT}
    {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt) (initiateCFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE uE bndE) ρ out)
    (hsPure : E2EPureExpr (Pt := Pt) sidE = true)
    (huPure : E2EPureExpr (Pt := Pt) uE = true)
    (hbPure : E2EPureExpr (Pt := Pt) bndE = true) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 (E2EBndShort (ℓ := ℓ) (bndE.eval ρ)) := by
  unfold initiateCFuel letV caseOptV bindV at hout
  obtain ⟨vsub, hvsub, vc1, -, h1⟩ := hout
  have hsubPure : E2EPureExpr (Pt := Pt)
      (.pair sidE (.pair (finValE (mkStepAPqxdhHooks ℓ P C K decT encT I₀) uE) bndE)) = true := by
    change (E2EPureExpr (Pt := Pt) sidE &&
      (E2EPureExpr (Pt := Pt) uE && E2EPureExpr (Pt := Pt) bndE)) = true
    simp only [hsPure, huPure, hbPure, Bool.and_self]
  have hbndEq : vsub.2.2 = bndE.eval ρ := congrArg (fun p => p.2.2) (suppE2E_pure_eq hvsub hsubPure)
  cases vc1
  · obtain ⟨vo1, hvo1, h2⟩ := h1
    cases vo1 with
    | none => exact suppE2E_rsE_none_delta h2 (by simp only [eval_v_cons, eval_v_refl])
    | some uFound =>
        have huMem := suppE2E_eFind_some_mem hvo1 rfl
        dsimp only [stPrin, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at huMem
        obtain ⟨_, -, vc2, -, h3⟩ := h2
        cases vc2
        · obtain ⟨ekASk, hekASk, _, -, _, -, _, -, _, -, vc3, -, h4⟩ := h3
          have hekSkLen := sBytes32C_supp_len hekASk
          cases vc3
          · obtain ⟨enc?, henc?, vo2, hvo2, h5⟩ := h4
            have hvo2Eq : vo2 = enc? := suppE2E_v_eq hvo2; subst vo2
            cases hEnc : enc? with
            | none =>
                rw [hEnc] at h5
                exact suppE2E_rsE_none_delta h5 (by simp only [eval_v_cons, eval_v_refl])
            | some sc =>
                rw [hEnc] at h5
                obtain ⟨_, hscCtLen⟩ := kemEncaps_hook_supp_len henc? sc hEnc
                obtain ⟨ekAPk, hekAPk, _, -, _, -, _, -, _, -,
                  drKeyReal, hdrKeyReal, _, -, _, -,
                  hdrOut, hhdrOut, sessV, hsessV,
                  prk?, hprk?, drKeyRand, ⟨vprk, hvprk, hcprk⟩,
                  fh, -, hret⟩ := h5
                have hekLen := x25519Base_hook_supp_len hekAPk
                have hdrRealLen := hkdfDerive96_hook_supp_len hdrKeyReal
                have hhdrEq := suppE2E_pure_eq hhdrOut rfl
                dsimp only [peIkPk, bndSpkId, bndOpkB, bndPqId, optMapE, eCaseOpt, v, ext_refl_wk,
                  ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ]
                  at hhdrEq
                have hsessEq := suppE2E_pure_eq hsessV rfl
                dsimp only [bndIkB, bndSpkB, bndOpkB, bndPqB, optMapE, eCaseOpt, isSomeE, v,
                  ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ]
                  at hsessEq
                have hvprkEq : vprk = prk? := suppE2E_v_eq hvprk; subst vprk
                have hdrRandOfKi : E2EKiRespLenInv (ρ.get stV) → DrKeyLen32 drKeyRand := by
                  intro hKi
                  have hprkLen := partnerRandKeyCFuel_supp_len nFuel hprk? fun vrs hvrs r hr => by
                    rw [suppE2E_pure_eq hvrs rfl] at hr
                    dsimp only [stResp, Expr.eval] at hr
                    simp only [eval_v_cons, eval_v_refl] at hr
                    exact (hKi.2.2.2 r hr).2
                  cases hPrk : prk? with
                  | none => rw [hPrk] at hcprk; exact sDrKey96C_supp_len hcprk
                  | some rk =>
                      rw [hPrk] at hcprk
                      rw [suppE2E_v_eq hcprk]
                      exact hprkLen rk hPrk
                have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
                dsimp only [eCaseOpt, rInitUnfreshE, rHdrE, v, ext_refl_wk, ext_step_wk, Expr.eval,
                  any_env_get_zero, any_env_get_succ] at hrEq
                obtain ⟨vst, vss, hvst, hvss, hstEq⟩ := suppE2E_setSessE_eq (suppE2E_rsE_snd hret)
                have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
                have hvssEq := suppE2E_pure_eq hvss rfl
                dsimp only [ieSetRandE, ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq,
                  ieSpkHon, ieOpkHon, iePqHon, ieEkSk, ieFresh, ieReal, ieHdr, ieTested, ieRev,
                  stSess, eLet, Expr.eval] at hvssEq
                simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvssEq
                rw [hrEq, hstEq, hvstEq, hvssEq]
                refine ⟨fun hKey => hKey,
                  fun hKi => ⟨hKi.1, hKi.2.1, fun s hs => ?_, hKi.2.2.2⟩,
                  fun hKey _ => ?_,
                  fun hbShort hKey hKi hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, fun s hs => ?_, hSt.2.2.2.2⟩⟩
                · rcases List.mem_cons.mp hs with rfl | hsOld
                  · rw [hsessEq]; exact ⟨hdrRealLen, hdrRandOfKi hKi⟩
                  · exact hKi.2.2.1 s hsOld
                · have hhdrLens : E2EHdrShort hdrOut := by rw [hhdrEq]; exact ⟨hKey.1 uFound huMem, hekLen, hscCtLen⟩
                  cases fh with
                  | none => exact ⟨hdrRealLen, hhdrLens⟩
                  | some _ => exact hhdrLens
                · rcases List.mem_cons.mp hs with rfl | hsOld
                  · have hhdrLens : E2EHdrShort hdrOut := by rw [hhdrEq]; exact ⟨hKey.1 uFound huMem, hekLen, hscCtLen⟩
                    rw [hsessEq, hbndEq]
                    refine ⟨hbShort.1, hbShort.2.1, ?_, hekSkLen, hdrRealLen, hdrRandOfKi hKi, hhdrLens⟩
                    rcases hOpt : (bndE.eval ρ).2.2.2.2.1 with _ | opk
                    · intro _ h; cases Option.mem_def.mp h
                    · intro pk hpk
                      rw [Option.mem_def] at hpk; injection hpk with hpkEq; rw [← hpkEq]
                      exact hbShort.2.2 opk (Option.mem_def.2 hOpt)
                  · exact hSt.2.2.2.1 s hsOld
          · exact suppE2E_rsE_none_delta h4 (by simp only [eval_v_cons, eval_v_refl])
        · exact suppE2E_rsE_none_delta h3 (by simp only [eval_v_cons, eval_v_refl])
  · exact suppE2E_rsE_none_delta h1 (by simp only [eval_v_cons, eval_v_refl])

private theorem acceptOpkBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {kE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {oE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_opk)}
    {hdrE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (acceptOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV kE jE oE hdrE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold acceptOpkBFuel letV caseOptV bindV at hout
  obtain ⟨vargs, -, vc1, hvc1, h1⟩ := hout
  cases vc1
  · have hGuardFalse := suppE2E_pure_eq hvc1 rfl
    dsimp only [mkStepAPqxdhHooks, e2ePureOp, optPu32EqE, natEqE, hdrSpkId, hdrPqId, hdrOpkId,
      hdrIkA, hdrEkA, finValE, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, e2eOps, Ops.sum,
      e2ePureOps, E2EPureOp.eval] at hGuardFalse
    have hGuardTrue :
        (decide (vargs.2.1.length = 32) && decide (vargs.2.2.1.length = 32)) = true :=
      (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
        (Bool.and_eq_true_iff.1 (of_false_eq_not hGuardFalse)).2).2).2
    obtain ⟨hIkEq, hEkEq⟩ := Bool.and_eq_true_iff.1 hGuardTrue
    have hHdrIk : vargs.2.1.length ≤ 32 := (of_decide_eq_true hIkEq).le
    have hHdrEk : vargs.2.2.1.length ≤ 32 := (of_decide_eq_true hEkEq).le
    obtain ⟨vc2, -, h2⟩ := h1
    cases vc2
    · obtain ⟨_, -, vc3, -, h3⟩ := h2
      cases vc3
      · obtain ⟨vo1, hvo1, h4⟩ := h3
        cases vo1 with
        | none => exact suppE2E_rsE_none_delta h4 (by simp only [eval_v_cons, eval_v_refl])
        | some kFound =>
            have hkMem := suppE2E_eFind_some_mem hvo1 rfl
            dsimp only [stPrin, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hkMem
            obtain ⟨vo2, hvo2, h5⟩ := h4
            cases vo2 with
            | none => exact suppE2E_rsE_none_delta h5 (by simp only [eval_v_cons, eval_v_refl])
            | some bFound =>
                have hbMem := suppE2E_eFind_some_mem hvo2 rfl
                dsimp only [stSpk, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hbMem
                obtain ⟨vo3, hvo3, h6⟩ := h5
                cases vo3 with
                | none => exact suppE2E_rsE_none_delta h6 (by simp only [eval_v_cons, eval_v_refl])
                | some oFound =>
                    have hoMem := suppE2E_eFind_some_mem hvo3 rfl
                    dsimp only [stOpk, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hoMem
                    obtain ⟨vc4, -, h7⟩ := h6
                    cases vc4
                    · obtain ⟨seenRes, hseenRes, acc?, hacc?, vo4, hvo4, h8⟩ := h7
                      have hseenEq := suppE2E_pure_eq hseenRes rfl
                      have hvo4Eq : vo4 = acc? := suppE2E_v_eq hvo4; subst vo4
                      cases hAcc : acc? with
                      | none =>
                          rw [hAcc] at h8
                          exact suppE2E_rsE_none_delta h8 (by simp only [eval_v_cons, eval_v_refl])
                      | some drKey =>
                          rw [hAcc] at h8
                          have hdrLen := acceptKeysC_supp_len hacc? drKey hAcc
                          obtain ⟨fh, -, st2, hst2, hret⟩ := h8
                          have hst2Eq : out.2 = st2 := suppE2E_rsE_snd hret
                          have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
                          dsimp only [eCaseOpt, rDrKeyE, rAcceptFreshE, v, Ext.wk, Ext.refl,
                            Ext.step, Expr.eval, Env.get] at hrEq
                          obtain ⟨vst1, vr, rk, hvst1, hvr, hrk, hst2'⟩ :=
                            recordRespCFuel_supp_eq (I₀ := I₀) nFuel hst2
                          obtain ⟨vst0, vos, vused, vseen, hvst0, hvos, hvseen, hvst1Eq⟩ :=
                            suppE2E_setAcceptOpkE_eq hvst1
                          have hvst0Eq := suppE2E_v_eq hvst0; simp only [eval_v_cons, eval_v_refl] at hvst0Eq
                          have hvrEq := suppE2E_pure_eq hvr rfl
                          dsimp only [peIkPk, beSpkPk, oePk, bePqPk, isSomeE, v, Ext.wk, Ext.refl,
                            Ext.step, Expr.eval, Env.get] at hvrEq
                          have hvosEq := suppE2E_pure_eq hvos rfl
                          have hvseenEq := suppE2E_pure_eq hvseen rfl
                          have hOpkPres : ∀ (Q : _ → Prop), (∀ o0 ∈ (ρ.get stV).2.2.2.1, Q o0) →
                              (∀ o0, Q o0 → Q (o0.1, o0.2.1, o0.2.2.1, true)) →
                              ∀ o ∈ vos, Q o := by
                            intro Q hQ hSet o ho
                            rw [hvosEq] at ho
                            dsimp only [eMap, oeSetConsE, stOpk, eLet, Expr.eval] at ho
                            simp only [eval_v_cons, eval_v_refl, env_get_zero] at ho
                            obtain ⟨o0, ho0Take, ho0Eq⟩ := List.mem_map.mp ho
                            have ho0 := hQ o0 (List.mem_of_mem_take ho0Take)
                            split_ifs at ho0Eq
                            · subst ho0Eq; exact hSet o0 ho0
                            · subst ho0Eq; exact ho0
                          rw [hrEq, hst2Eq, hst2', hvst1Eq, hvst0Eq]
                          refine ⟨fun hKey => ⟨hKey.1, hKey.2.1, hOpkPres _ hKey.2.2.1 (fun _ h => h), hKey.2.2.2⟩,
                            fun hKi => ⟨hKi.1, hKi.2.1, hKi.2.2.1, fun r hr => ?_⟩,
                            fun _ _ => by cases fh <;> [exact hdrLen; trivial],
                            fun _ hKey hKi hSt => ⟨hSt.1, hSt.2.1, hOpkPres _ hSt.2.2.1 (fun _ h => h),
                              hSt.2.2.2.1, fun r hr => ?_, fun ke hke => ?_, hSt.2.2.2.2.2.2⟩⟩
                          · have hrkLen := hrk (by rw [hvst1Eq, hvst0Eq]; exact fun s hs => (hKi.2.2.1 s hs).2)
                            rcases List.mem_cons.mp hr with rfl | hrOld
                            · rw [hvrEq]; exact ⟨hdrLen, hrkLen⟩
                            · exact hKi.2.2.2 r hrOld
                          · have hrkLen := hrk (by rw [hvst1Eq, hvst0Eq]; exact fun s hs => (hKi.2.2.1 s hs).2)
                            rcases List.mem_cons.mp hr with rfl | hrOld
                            · rw [hvrEq]
                              refine ⟨hKey.1 kFound hkMem, hKey.2.1 bFound hbMem, ?_,
                                (hSt.2.1 bFound hbMem).2.2.1, ⟨hHdrIk, hHdrEk⟩, hdrLen, hrkLen⟩
                              intro pk hpk; rw [Option.mem_def] at hpk; injection hpk with hpkEq
                              exact hpkEq ▸ hKey.2.2.1 oFound hoMem
                            · exact hSt.2.2.2.2.1 r hrOld
                          · rw [hvseenEq] at hke
                            dsimp only [Expr.eval] at hke; simp only [eval_v_cons, eval_v_refl] at hke
                            rw [hseenEq] at hke
                            dsimp only [checkSeenEFuel, stSeen, hdrPqId, hdrSpkId, hdrEkA, finValE,
                              mkStepAPqxdhHooks, e2ePureOp, eLet, v, Ext.wk, Ext.refl, Ext.step,
                              Expr.eval, any_env_get_zero, any_env_get_succ] at hke
                            exact forall_mem_snd_ite_cons _ _ _ (fun ke => ke.2.2.2.length ≤ 32)
                              hHdrEk hSt.2.2.2.2.2.1 ke hke
                    · exact suppE2E_rsE_none_delta h7 (by simp only [eval_v_cons, eval_v_refl])
      · exact suppE2E_rsE_none_delta h3 (by simp only [eval_v_cons, eval_v_refl])
    · exact suppE2E_rsE_none_delta h2 (by simp only [eval_v_cons, eval_v_refl])
  · exact suppE2E_rsE_none_delta h1 (by simp only [eval_v_cons, eval_v_refl])

private theorem acceptNoOpkBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {kE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {lE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_no_opk)}
    {hdrE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.hdrT}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (acceptNoOpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV kE jE lE hdrE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold acceptNoOpkBFuel letV caseOptV bindV at hout
  obtain ⟨vargs, -, vc1, hvc1, h1⟩ := hout
  cases vc1
  · have hGuardFalse := suppE2E_pure_eq hvc1 rfl
    dsimp only [mkStepAPqxdhHooks, e2ePureOp, isNoneE, natEqE, hdrSpkId, hdrPqId, hdrOpkId, hdrIkA,
      hdrEkA, finValE, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get, e2eOps, Ops.sum,
      e2ePureOps, E2EPureOp.eval] at hGuardFalse
    have hGuardTrue :
        (decide (vargs.2.1.length = 32) && decide (vargs.2.2.1.length = 32)) = true :=
      (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
        (Bool.and_eq_true_iff.1 (of_false_eq_not hGuardFalse)).2).2).2
    obtain ⟨hIkEq, hEkEq⟩ := Bool.and_eq_true_iff.1 hGuardTrue
    have hHdrIk : vargs.2.1.length ≤ 32 := (of_decide_eq_true hIkEq).le
    have hHdrEk : vargs.2.2.1.length ≤ 32 := (of_decide_eq_true hEkEq).le
    obtain ⟨vc2, -, h2⟩ := h1
    cases vc2
    · obtain ⟨_, -, vc3, -, h3⟩ := h2
      cases vc3
      · obtain ⟨vo1, hvo1, h4⟩ := h3
        cases vo1 with
        | none => exact suppE2E_rsE_none_delta h4 (by simp only [eval_v_cons, eval_v_refl])
        | some kFound =>
            have hkMem := suppE2E_eFind_some_mem hvo1 rfl
            dsimp only [stPrin, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hkMem
            obtain ⟨vo2, hvo2, h5⟩ := h4
            cases vo2 with
            | none => exact suppE2E_rsE_none_delta h5 (by simp only [eval_v_cons, eval_v_refl])
            | some bFound =>
                have hbMem := suppE2E_eFind_some_mem hvo2 rfl
                dsimp only [stSpk, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hbMem
                obtain ⟨seenRes, hseenRes, acc?, hacc?, vo3, hvo3, h6⟩ := h5
                have hseenEq := suppE2E_pure_eq hseenRes rfl
                have hvo3Eq : vo3 = acc? := suppE2E_v_eq hvo3; subst vo3
                cases hAcc : acc? with
                | none =>
                    rw [hAcc] at h6
                    exact suppE2E_rsE_none_delta h6 (by simp only [eval_v_cons, eval_v_refl])
                | some drKey =>
                    rw [hAcc] at h6
                    have hdrLen := acceptKeysC_supp_len hacc? drKey hAcc
                    obtain ⟨fh, -, st2, hst2, hret⟩ := h6
                    have hst2Eq : out.2 = st2 := suppE2E_rsE_snd hret
                    have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
                    dsimp only [eCaseOpt, rDrKeyE, rAcceptFreshE, v, Ext.wk, Ext.refl, Ext.step,
                      Expr.eval, Env.get] at hrEq
                    obtain ⟨vst1, vr, rk, hvst1, hvr, hrk, hst2'⟩ :=
                      recordRespCFuel_supp_eq (I₀ := I₀) nFuel hst2
                    obtain ⟨vst0, vused, vseen, hvst0, hvseen, hvst1Eq⟩ :=
                      suppE2E_setAcceptNoOpkE_eq hvst1
                    have hvst0Eq := suppE2E_v_eq hvst0; simp only [eval_v_cons, eval_v_refl] at hvst0Eq
                    have hvrEq := suppE2E_pure_eq hvr rfl
                    dsimp only [peIkPk, beSpkPk, bePqPk, isSomeE, v, Ext.wk, Ext.refl, Ext.step,
                      Expr.eval, Env.get] at hvrEq
                    have hvseenEq := suppE2E_pure_eq hvseen rfl
                    rw [hrEq, hst2Eq, hst2', hvst1Eq, hvst0Eq]
                    refine ⟨fun hKey => hKey,
                      fun hKi => ⟨hKi.1, hKi.2.1, hKi.2.2.1, fun r hr => ?_⟩,
                      fun _ _ => by cases fh <;> [exact hdrLen; trivial],
                      fun _ hKey hKi hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1,
                        hSt.2.2.2.1, fun r hr => ?_, fun ke hke => ?_, hSt.2.2.2.2.2.2⟩⟩
                    · have hrkLen := hrk (by rw [hvst1Eq, hvst0Eq]; exact fun s hs => (hKi.2.2.1 s hs).2)
                      rcases List.mem_cons.mp hr with rfl | hrOld
                      · rw [hvrEq]; exact ⟨hdrLen, hrkLen⟩
                      · exact hKi.2.2.2 r hrOld
                    · have hrkLen := hrk (by rw [hvst1Eq, hvst0Eq]; exact fun s hs => (hKi.2.2.1 s hs).2)
                      rcases List.mem_cons.mp hr with rfl | hrOld
                      · rw [hvrEq]
                        exact ⟨hKey.1 kFound hkMem, hKey.2.1 bFound hbMem,
                          (fun _ h => by cases Option.mem_def.mp h),
                          (hSt.2.1 bFound hbMem).2.2.1, ⟨hHdrIk, hHdrEk⟩, hdrLen, hrkLen⟩
                      · exact hSt.2.2.2.2.1 r hrOld
                    · rw [hvseenEq] at hke
                      dsimp only [Expr.eval] at hke; simp only [eval_v_cons, eval_v_refl] at hke
                      rw [hseenEq] at hke
                      dsimp only [checkSeenEFuel, stSeen, hdrPqId, hdrSpkId, hdrEkA, finValE,
                        mkStepAPqxdhHooks, e2ePureOp, eLet, v, Ext.wk, Ext.refl, Ext.step, Expr.eval,
                        any_env_get_zero, any_env_get_succ] at hke
                      exact forall_mem_snd_ite_cons _ _ _ (fun ke => ke.2.2.2.length ≤ 32)
                        hHdrEk hSt.2.2.2.2.2.1 ke hke
      · exact suppE2E_rsE_none_delta h3 (by simp only [eval_v_cons, eval_v_refl])
    · exact suppE2E_rsE_none_delta h2 (by simp only [eval_v_cons, eval_v_refl])
  · exact suppE2E_rsE_none_delta h1 (by simp only [eval_v_cons, eval_v_refl])

private theorem testBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (testBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold testBFuel letV caseOptV at hout
  obtain ⟨_, -, vc, -, h1⟩ := hout
  cases vc
  · obtain ⟨vo1, hvo1, h2⟩ := h1
    cases vo1 with
    | none =>
        obtain ⟨vo2, hvo2, h3⟩ := h2
        cases vo2 with
        | none => exact suppE2E_rsE_none_delta h3 (by simp only [eval_v_cons, eval_v_refl])
        | some rFound =>
            have hrMem := suppE2E_eFind_some_mem hvo2 rfl
            dsimp only [stResp, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrMem
            have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h3) rfl
            simp only [rDrKeyE, stSecb, reReal, reRand, eval_v_cons, eval_v_refl, env_get_zero,
              Expr.eval] at hrEq
            obtain ⟨vst, vrs, hvst, hvrs, hstEq⟩ := suppE2E_setRespE_eq (suppE2E_rsE_snd h3)
            have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
            have hvrsEq := suppE2E_pure_eq hvrs rfl
            have hMapR : ∀ (Q : _ → Prop), (∀ r0 ∈ (ρ.get stV).2.2.2.2.2.1, Q r0) →
                (∀ r0, Q r0 → Q (r0.1, r0.2.1, r0.2.2.1, r0.2.2.2.1, r0.2.2.2.2.1, r0.2.2.2.2.2.1,
                  r0.2.2.2.2.2.2.1, r0.2.2.2.2.2.2.2.1, r0.2.2.2.2.2.2.2.2.1, true, r0.2.2.2.2.2.2.2.2.2.2)) →
                ∀ r ∈ vrs, Q r := by
              intro Q hQ hSet r hr
              rw [hvrsEq] at hr
              dsimp only [eMap, reSetTestedE, reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon,
                reReal, reRand, reRev, eLet, stResp, Expr.eval] at hr
              simp only [eval_v_cons, eval_v_refl, env_get_zero] at hr
              obtain ⟨r0, hr0Take, hr0Eq⟩ := List.mem_map.mp hr
              have hr0 := hQ r0 (List.mem_of_mem_take hr0Take)
              split_ifs at hr0Eq
              · subst hr0Eq; exact hSet r0 hr0
              · subst hr0Eq; exact hr0
            rw [hrEq, hstEq, hvstEq]
            refine ⟨fun hKey => hKey,
              fun hKi => ⟨hKi.1, hKi.2.1, hKi.2.2.1, hMapR _ hKi.2.2.2 (fun _ h => h)⟩,
              fun _ hKi => ?_,
              fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1,
                hMapR _ hSt.2.2.2.2.1 (fun _ h => h), hSt.2.2.2.2.2⟩⟩
            have hrKi := hKi.2.2.2 rFound hrMem
            by_cases hb : (ρ.get stV).1 = true
            · simp only [hb, ↓reduceIte, E2EKiRespShort]; exact hrKi.1
            · simp only [hb, E2EKiRespShort]; exact hrKi.2
    | some eFound =>
        have heMem := suppE2E_eFind_some_mem hvo1 rfl
        dsimp only [stSess, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at heMem
        have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h2) rfl
        simp only [rDrKeyE, stSecb, ieReal, ieRand, eval_v_cons, eval_v_refl, env_get_zero,
          Expr.eval] at hrEq
        obtain ⟨vst, vss, hvst, hvss, hstEq⟩ := suppE2E_setSessE_eq (suppE2E_rsE_snd h2)
        have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
        have hvssEq := suppE2E_pure_eq hvss rfl
        have hMapS : ∀ (Q : _ → Prop), (∀ s0 ∈ (ρ.get stV).2.2.2.2.1, Q s0) →
            (∀ s0, Q s0 → Q (s0.1, s0.2.1, s0.2.2.1, s0.2.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1,
              s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.1,
              s0.2.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.2.2.1,
              s0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, true, s0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) →
            ∀ s ∈ vss, Q s := by
          intro Q hQ hSet s hs
          rw [hvssEq] at hs
          dsimp only [eMap, ieSetTestedE, ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq,
            ieSpkHon, ieOpkHon, iePqHon, ieEkSk, ieFresh, ieReal, ieRand, ieHdr, ieRev, eLet, stSess,
            Expr.eval] at hs
          simp only [eval_v_cons, eval_v_refl, env_get_zero] at hs
          obtain ⟨s0, hs0Take, hs0Eq⟩ := List.mem_map.mp hs
          have hs0 := hQ s0 (List.mem_of_mem_take hs0Take)
          split_ifs at hs0Eq
          · subst hs0Eq; exact hSet s0 hs0
          · subst hs0Eq; exact hs0
        rw [hrEq, hstEq, hvstEq]
        refine ⟨fun hKey => hKey,
          fun hKi => ⟨hKi.1, hKi.2.1, hMapS _ hKi.2.2.1 (fun _ h => h), hKi.2.2.2⟩,
          fun _ hKi => ?_,
          fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1,
            hMapS _ hSt.2.2.2.1 (fun _ h => h), hSt.2.2.2.2⟩⟩
        have heKi := hKi.2.2.1 eFound heMem
        by_cases hb : (ρ.get stV).1 = true
        · simp only [hb, ↓reduceIte, E2EKiRespShort]; exact heKi.1
        · simp only [hb, E2EKiRespShort]; exact heKi.2
  · exact suppE2E_rsE_none_delta h1 (by simp only [eval_v_cons, eval_v_refl])

private theorem ro1KeyRealB_supp_delta
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {secE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 192)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (ro1KeyRealB (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) stV secE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold ro1KeyRealB bindV at hout
  obtain ⟨dk, hdk, hret⟩ := hout
  have hdkLen := hkdfDerive96_hook_supp_len hdk
  have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
  dsimp only [rDrKeyE, v, Ext.wk, Ext.refl, Expr.eval, Env.get] at hrEq
  have hstEq : out.2 = ρ.get stV := by
    have h := suppE2E_rsE_snd hret
    simpa only [SuppE2E, SuppEBy, v, Ext.wk, Ext.refl, Ext.step, env_get_succ] using h
  rw [hrEq, hstEq]
  exact ⟨id, id, fun _ _ => hdkLen, fun _ _ _ hSt => hSt⟩

private theorem revealDh1KeyRealB_supp_delta
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (revealDh1KeyRealB (S := S)
      (O := e2eOps ℓ P C K decT encT)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀) stV) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold revealDh1KeyRealB at hout
  exact suppE2E_rsE_none_delta hout (by simp only [eval_v_refl])

private theorem revealBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (revealBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV sidE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold revealBFuel letV caseOptV at hout
  obtain ⟨_, -, vo1, hvo1, h1⟩ := hout
  cases vo1 with
  | none =>
      obtain ⟨vo2, hvo2, h2⟩ := h1
      cases vo2 with
      | none => exact suppE2E_rsE_none_delta h2 (by simp only [eval_v_cons, eval_v_refl])
      | some rFound =>
          have hrMem := suppE2E_eFind_some_mem hvo2 rfl
          dsimp only [stResp, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrMem
          obtain ⟨vc, -, h3⟩ := h2
          cases vc
          · have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h3) rfl
            dsimp only [rDrKeyE, reReal, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrEq
            obtain ⟨vst, vrs, hvst, hvrs, hstEq⟩ := suppE2E_setRespE_eq (suppE2E_rsE_snd h3)
            have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
            have hvrsEq := suppE2E_pure_eq hvrs rfl
            have hMapR : ∀ (Q : _ → Prop), (∀ r0 ∈ (ρ.get stV).2.2.2.2.2.1, Q r0) →
                (∀ r0, Q r0 → Q (r0.1, r0.2.1, r0.2.2.1, r0.2.2.2.1, r0.2.2.2.2.1, r0.2.2.2.2.2.1,
                  r0.2.2.2.2.2.2.1, r0.2.2.2.2.2.2.2.1, r0.2.2.2.2.2.2.2.2.1, r0.2.2.2.2.2.2.2.2.2.1, true)) →
                ∀ r ∈ vrs, Q r := by
              intro Q hQ hSet r hr
              rw [hvrsEq] at hr
              dsimp only [eMap, reSetRevE, reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal,
                reRand, reTested, eLet, stResp, Expr.eval] at hr
              simp only [eval_v_cons, eval_v_refl, env_get_zero] at hr
              obtain ⟨r0, hr0Take, hr0Eq⟩ := List.mem_map.mp hr
              have hr0 := hQ r0 (List.mem_of_mem_take hr0Take)
              split_ifs at hr0Eq
              · subst hr0Eq; exact hSet r0 hr0
              · subst hr0Eq; exact hr0
            rw [hrEq, hstEq, hvstEq]
            exact ⟨fun hKey => hKey,
              fun hKi => ⟨hKi.1, hKi.2.1, hKi.2.2.1, hMapR _ hKi.2.2.2 (fun _ h => h)⟩,
              fun _ hKi => (hKi.2.2.2 rFound hrMem).1,
              fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1,
                hMapR _ hSt.2.2.2.2.1 (fun _ h => h), hSt.2.2.2.2.2⟩⟩
          · exact suppE2E_rsE_none_delta h3 (by simp only [eval_v_cons, eval_v_refl])
  | some eFound =>
      have heMem := suppE2E_eFind_some_mem hvo1 rfl
      dsimp only [stSess, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at heMem
      obtain ⟨vc, -, h2⟩ := h1
      cases vc
      · have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h2) rfl
        dsimp only [rDrKeyE, ieReal, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrEq
        obtain ⟨vst, vss, hvst, hvss, hstEq⟩ := suppE2E_setSessE_eq (suppE2E_rsE_snd h2)
        have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
        have hvssEq := suppE2E_pure_eq hvss rfl
        have hMapS : ∀ (Q : _ → Prop), (∀ s0 ∈ (ρ.get stV).2.2.2.2.1, Q s0) →
            (∀ s0, Q s0 → Q (s0.1, s0.2.1, s0.2.2.1, s0.2.2.2.1, s0.2.2.2.2.1, s0.2.2.2.2.2.1,
              s0.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.1,
              s0.2.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.2.2.1,
              s0.2.2.2.2.2.2.2.2.2.2.2.2.2.1, s0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, true)) →
            ∀ s ∈ vss, Q s := by
          intro Q hQ hSet s hs
          rw [hvssEq] at hs
          dsimp only [eMap, ieSetRevE, ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq,
            ieSpkHon, ieOpkHon, iePqHon, ieEkSk, ieFresh, ieReal, ieRand, ieHdr, ieTested, eLet,
            stSess, Expr.eval] at hs
          simp only [eval_v_cons, eval_v_refl, env_get_zero] at hs
          obtain ⟨s0, hs0Take, hs0Eq⟩ := List.mem_map.mp hs
          have hs0 := hQ s0 (List.mem_of_mem_take hs0Take)
          split_ifs at hs0Eq
          · subst hs0Eq; exact hSet s0 hs0
          · subst hs0Eq; exact hs0
        rw [hrEq, hstEq, hvstEq]
        exact ⟨fun hKey => hKey,
          fun hKi => ⟨hKi.1, hKi.2.1, hMapS _ hKi.2.2.1 (fun _ h => h), hKi.2.2.2⟩,
          fun _ hKi => (hKi.2.2.1 eFound heMem).1,
          fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1,
            hMapS _ hSt.2.2.2.1 (fun _ h => h), hSt.2.2.2.2⟩⟩
      · exact suppE2E_rsE_none_delta h2 (by simp only [eval_v_cons, eval_v_refl])

private theorem registerB_supp_delta
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {skE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.PB 32)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (registerB (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) stV skE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold registerB letV bindV at hout
  obtain ⟨skV, -, vc, hvc, h1⟩ := hout
  cases vc
  · have hGuardFalse := suppE2E_pure_eq hvc rfl
    dsimp only [mkStepAPqxdhHooks, e2ePureOp, natEqE, v, Ext.wk, Ext.refl, Expr.eval, Env.get,
      e2eOps, Ops.sum, e2ePureOps, E2EPureOp.eval] at hGuardFalse
    have hskLen : skV.length ≤ 32 := (of_decide_eq_true (of_false_eq_not hGuardFalse)).le
    obtain ⟨pk, hpk, hret⟩ := h1
    have hpkLen := x25519Base_hook_supp_len hpk
    have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
    dsimp only [rPkE, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrEq
    obtain ⟨vst, vak, hvst, hvak, hstEq⟩ := suppE2E_setAdvE_eq (suppE2E_rsE_snd hret)
    have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
    have hvakEq := suppE2E_pure_eq hvak rfl
    dsimp only [stAdv, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hvakEq
    rw [hrEq, hstEq, hvstEq, hvakEq]
    refine ⟨fun hKey => ⟨hKey.1, hKey.2.1, hKey.2.2.1, fun ae hae => ?_⟩,
      id, fun _ _ => hpkLen,
      fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1,
        fun ae hae => ?_⟩⟩
    · rcases List.mem_cons.mp hae with rfl | haeOld; exact hpkLen; exact hKey.2.2.2 ae haeOld
    · rcases List.mem_cons.mp hae with rfl | haeOld; exact hskLen; exact hSt.2.2.2.2.2.2 ae haeOld
  · exact suppE2E_rsE_none_delta h1 (by simp only [eval_v_cons, eval_v_refl])

private theorem revealSpkBFuel_supp_delta {nFuel : ℕ}
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (revealSpkBFuel (S := S)
      (I := Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ I₀)
      (mkStepAPqxdhHooks ℓ P C K decT encT I₀) nFuel stV uE jE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold revealSpkBFuel letV caseOptV at hout
  obtain ⟨_, -, vo, hvo, h1⟩ := hout
  cases vo with
  | none => exact suppE2E_rsE_none_delta h1 (by simp only [eval_v_cons, eval_v_refl])
  | some bFound =>
      have hbMem := suppE2E_eFind_some_mem hvo rfl
      dsimp only [stSpk, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hbMem
      have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h1) rfl
      dsimp only [rSpkSkE, beSpkSk, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, Env.get] at hrEq
      obtain ⟨vst, vbs, hvst, hvbs, hstEq⟩ := suppE2E_setSpkE_eq (suppE2E_rsE_snd h1)
      have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
      have hvbsEq := suppE2E_pure_eq hvbs rfl
      have hMapB : ∀ (Q : _ → Prop), (∀ b0 ∈ (ρ.get stV).2.2.1, Q b0) →
          (∀ b0, Q b0 → Q (b0.1, b0.2.1, b0.2.2.1, b0.2.2.2.1, b0.2.2.2.2.1,
            b0.2.2.2.2.2.1, b0.2.2.2.2.2.2.1, true)) →
          ∀ b ∈ vbs, Q b := by
        intro Q hQ hSet b hb
        rw [hvbsEq] at hb
        dsimp only [eMap, beSetRevE, beSpkSk, beSpkPk, beSpkSig, bePqSk, bePqPk, bePqSig, eLet,
          stSpk, Expr.eval] at hb
        simp only [eval_v_cons, eval_v_refl, env_get_zero] at hb
        obtain ⟨b0, hb0Take, hb0Eq⟩ := List.mem_map.mp hb
        have hb0 := hQ b0 (List.mem_of_mem_take hb0Take)
        split_ifs at hb0Eq
        · subst hb0Eq; exact hSet b0 hb0
        · subst hb0Eq; exact hb0
      rw [hrEq, hstEq, hvstEq]
      exact ⟨fun hKey => ⟨hKey.1, hMapB _ hKey.2.1 (fun _ h => h), hKey.2.2⟩,
        fun hKi => ⟨hKi.1, hMapB _ hKi.2.1 (fun _ h => h), hKi.2.2⟩,
        fun _ hKi => hKi.2.1 bFound hbMem,
        fun _ _ _ hSt => ⟨hSt.1, hMapB _ hSt.2.1 (fun _ h => h), hSt.2.2⟩⟩

theorem pqxdh1KeyRealStepClampedC_supp_delta {nAdv : ℕ}
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {qE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.keyIndQT S)}
    {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt)
      (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT I₀ nAdv stE qE) ρ out)
    (hstPure : E2EPureExpr (Pt := Pt) stE = true)
    (hqPure : E2EPureExpr (Pt := Pt) qE = true) :
    E2EStStepDelta (stE.eval ρ) out.2 out.1 (E2EBundleShortKQ (S := S) (ℓ := ℓ) (qE.eval ρ)) := by
  unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG at hout
  obtain ⟨_, ⟨va, vq, hva, hvq, rfl⟩, _, ⟨_, rfl, rfl⟩, hbody⟩ := hout
  rw [suppE2E_eq_eval_of_pure stE ρ hstPure hva,
      suppE2E_eq_eval_of_pure qE ρ hqPure hvq] at hbody
  unfold pqxdh1KeyRealBodyClampedG at hbody
  obtain ⟨s1, hs1, hb1⟩ := hbody
  have hs1Eq := suppE2E_eq_eval_of_pure _ _ rfl hs1
  dsimp only [v, Ext.wk, Ext.refl, Ext.step, Expr.eval, any_env_get_zero, any_env_get_succ] at hs1Eq
  subst s1
  rcases hq0 : qE.eval ρ with _ | r1
  · rw [hq0] at hb1; exact initPrin1KeyBFuel_supp_delta hb1
  · rw [hq0] at hb1; obtain ⟨s2, hs2, hb2⟩ := hb1; have : s2 = r1 := hs2; subst s2
    rcases r1 with _ | r2
    · exact corruptBFuel_supp_delta hb2
    · obtain ⟨s3, hs3, hb3⟩ := hb2; have : s3 = r2 := hs3; subst s3
      rcases r2 with _ | r3
      · exact genSpkBFuel_supp_delta hb3
      · obtain ⟨s4, hs4, hb4⟩ := hb3; have : s4 = r3 := hs4; subst s4
        rcases r3 with _ | r4
        · exact genOpkBFuel_supp_delta hb4
        · obtain ⟨s5, hs5, hb5⟩ := hb4; have : s5 = r4 := hs5; subst s5
          rcases r4 with uib | r5
          · unfold initiateOpkBFuel at hb5; obtain ⟨vb, -, hbr⟩ := hb5
            cases vb
            · exact initiateCFuel_supp_delta hbr rfl rfl rfl
            · exact suppE2E_rsE_none_delta hbr rfl
          · obtain ⟨s6, hs6, hb6⟩ := hb5; have : s6 = r5 := hs6; subst s6
            rcases r5 with uib | r6
            · unfold initiateNoOpkBFuel at hb6; obtain ⟨vb, -, hbr⟩ := hb6
              cases vb
              · exact initiateCFuel_supp_delta hbr rfl rfl rfl
              · exact suppE2E_rsE_none_delta hbr rfl
            · obtain ⟨s7, hs7, hb7⟩ := hb6; have : s7 = r6 := hs7; subst s7
              rcases r6 with _ | r7
              · exact acceptOpkBFuel_supp_delta hb7
              · obtain ⟨s8, hs8, hb8⟩ := hb7; have : s8 = r7 := hs8; subst s8
                rcases r7 with _ | r8
                · exact acceptNoOpkBFuel_supp_delta hb8
                · obtain ⟨s9, hs9, hb9⟩ := hb8; have : s9 = r8 := hs9; subst s9
                  rcases r8 with _ | r9
                  · exact testBFuel_supp_delta hb9
                  · obtain ⟨s10, hs10, hb10⟩ := hb9; have : s10 = r9 := hs10; subst s10
                    rcases r9 with _ | r10
                    · exact ro1KeyRealB_supp_delta hb10
                    · obtain ⟨s11, hs11, hb11⟩ := hb10; have : s11 = r10 := hs11; subst s11
                      rcases r10 with _ | r11
                      · exact revealDh1KeyRealB_supp_delta hb11
                      · obtain ⟨s12, hs12, hb12⟩ := hb11; have : s12 = r11 := hs12; subst s12
                        rcases r11 with _ | r12
                        · exact revealBFuel_supp_delta hb12
                        · obtain ⟨s13, hs13, hb13⟩ := hb12; have : s13 = r12 := hs13; subst s13
                          rcases r12 with _ | _
                          · exact registerB_supp_delta hb13
                          · exact revealSpkBFuel_supp_delta hb13

theorem pqxdhTestStepC_supp_delta {nFuel : ℕ}
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S)}
    {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt)
      (pqxdhTestStepC (Pt := Pt) ℓ S P C K decT encT I₀ nFuel stE sidE) ρ out)
    (hstPure : E2EPureExpr (Pt := Pt) stE = true) :
    E2EStStepDelta (stE.eval ρ) out.2 out.1 True := by
  unfold pqxdhTestStepC pqxdhTestStepG at hout
  obtain ⟨_, ⟨va, _, hva, -, rfl⟩, _, ⟨_, rfl, rfl⟩, hbody⟩ := hout
  rw [suppE2E_eq_eval_of_pure stE ρ hstPure hva] at hbody
  exact testBFuel_supp_delta hbody

theorem pqxdhRevealSpkStepC_supp_delta {nFuel : ℕ}
    {stE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eKeyIndStateTy ℓ S)}
    {uE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_id)}
    {jE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.FinT S.N_recv)}
    {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt)
      (pqxdhRevealSpkStepC (Pt := Pt) ℓ S P C K decT encT I₀ nFuel stE uE jE) ρ out)
    (hstPure : E2EPureExpr (Pt := Pt) stE = true) :
    E2EStStepDelta (stE.eval ρ) out.2 out.1 True := by
  unfold pqxdhRevealSpkStepC pqxdhRevealSpkStepG at hout
  obtain ⟨_, ⟨va, _, hva, -, rfl⟩, _, ⟨_, rfl, rfl⟩, hbody⟩ := hout
  rw [suppE2E_eq_eval_of_pure stE ρ hstPure hva] at hbody
  exact revealSpkBFuel_supp_delta hbody

end PqxdhDeltaWalk

/-! ## §5. Unified Driver Subprogram Preservation -/

section DriverSubprograms

variable {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
  {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {Γ : List (Ty (e2eSig ℓ))}

private theorem finishStartSpkGenE_supp_all
    (qStart nPrins nBundles nOpks nSends : ℕ)
    (bModeE : Expr (e2eOps ℓ P C K decT encT) Γ (.opt .bool))
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr (e2eOps ℓ P C K decT encT) Γ
      (.prod (CryptoVerification.E2E.Costed.sidT S)
        (.prod CryptoVerification.E2E.Costed.keyIndRT
          (.prod CryptoVerification.E2E.Costed.keyIndRT CryptoVerification.E2E.Costed.BV256))))
    (ρ : Env Γ) {out : (Ty.prod (.opt .nat) (e2eDrvStateTy S ℓ)).denote}
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hout : SuppE2E (Pt := Pt)
      (finishStartSpkGenE qStart nPrins nBundles nOpks nSends bModeE σE argsE) ρ out) :
    out.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
      (out.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧ out.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∨
        out.2.2.2.2.1.length ≤ qStart + 1 ∧ out.2.2.2.2.2.1.length ≤ qStart + 1) ∧
      (E2EMirrorShort (σE.eval ρ).1 → E2EInstsHdrShort (σE.eval ρ).2.2.2.1 →
        E2EMirrorShort out.2.1 ∧ E2EInstsHdrShort out.2.2.2.2.1) := by
  unfold finishStartSpkGenE eLet eCaseOpt at hout
  obtain ⟨_, ⟨_, _, ⟨_, vσ, -, hvσ, rfl⟩, -, rfl⟩, vg, hvg, hc1⟩ := hout
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at hvg hc1
  cases vg with
  | none =>
      rw [suppE2E_pure_eq hc1 rfl]
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, fun hM hI => ⟨hM, hI⟩⟩
  | some gHit =>
      obtain ⟨vs, hvs, hc2⟩ := hc1
      cases vs with
      | none =>
          rw [suppE2E_pure_eq hc2 rfl]
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, fun hM hI => ⟨hM, hI⟩⟩
      | some slotPair =>
          rw [suppE2E_pure_eq hc2 rfl]
          refine ⟨rfl, Or.inr ⟨List.length_take_le _ _, List.length_take_le _ _⟩, fun hMir hInst => ⟨hMir, ?_⟩⟩
          have hgHdr := bhE2EGuardE_supp_some_hdr qStart nPrins nBundles nOpks nSends hvg rfl
            (by dsimp only [v, Ext.wk, Ext.refl, Expr.eval, any_env_get_zero]; exact hMir)
          have hsHdr := finishStartSlotE_supp_some_hdr hvs rfl
            (by dsimp only [v, Ext.wk, Ext.refl, Expr.eval, any_env_get_zero]; exact hgHdr)
          intro d hd
          dsimp only [drvSetInstsAndMetaE, drvBase, drvCorrPrins, drvRevSpks, drvInsts, listSnocE,
            eLet, v, Ext.wk, Ext.refl, Ext.step, Expr.eval, any_env_get_zero, any_env_get_succ] at hd
          rcases List.mem_append.1 (List.mem_of_mem_take hd) with hdOld | hdNew
          · exact hInst d hdOld
          · rcases List.mem_singleton.1 hdNew with rfl; exact hsHdr

private theorem promoteSlotKE_supp_all (nInsts : ℕ)
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (idxOptE : Expr (e2eOps ℓ P C K decT encT) Γ (.opt .nat))
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (ρ : Env Γ)
    {res : (Ty.sum (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
      (.prod CryptoVerification.E2E.Costed.prefixCtxT
        (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))).denote}
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hres : SuppE2E (Pt := Pt) (promoteSlotKE nInsts kE idxOptE σE) ρ res) :
    let d0 := σE.eval ρ
    let d' : (e2eDrvStateTy S ℓ).denote := Sum.elim (fun p => p.2) (fun p => p.2.2) res
    d'.2.2.2.2.2.1 = d0.2.2.2.2.2.1 ∧
      d'.2.2.2.1.length ≤ d0.2.2.2.1.length ∧
      d'.2.2.2.2.1 = d0.2.2.2.2.1 ∧
      (E2EDrvShort d0 → E2EDrvShort d') := by
  intro d0
  unfold promoteSlotKE eLet eCaseOpt at hres
  obtain ⟨_, ⟨_, _, -, ⟨_, vσ, -, hvσ, rfl⟩, rfl⟩, vc, -, hite⟩ := hres
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at hite
  cases vc
  · rw [suppE2E_pure_eq hite rfl]
    exact ⟨rfl, le_rfl, rfl, id⟩
  · obtain ⟨vd, hvd, hcopt⟩ := hite
    cases vd with
    | none =>
        dsimp only at hcopt
        obtain ⟨_, ⟨_, _, -, ⟨_, hd', -, hd'Supp, rfl⟩, rfl⟩, rfl⟩ := hcopt
        unfold drvSetInstsAndPausedE eLet at hd'Supp
        obtain ⟨_, ⟨vσ1, _, hvσ1, ⟨vins, _, hvins, -, rfl⟩, rfl⟩, hbody⟩ := hd'Supp
        have hvσ1' := suppE2E_pure_eq hvσ1 rfl
        dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ] at hvσ1'
        have hvσ1Eq : vσ1 = d0 := hvσ1'; subst hvσ1Eq
        have hvins' := suppE2E_pure_eq hvins rfl
        dsimp only [drvInsts, v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ] at hvins'
        subst vins
        rw [suppE2E_pure_eq hbody rfl]
        exact ⟨rfl, le_rfl, rfl, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    | some dHit =>
        have hvdEq := (suppE2E_pure_eq hvd rfl).symm
        dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.listGetOptE, drvInsts, eLet, Expr.v0,
          Expr.v1, Expr.v2, v, Ext.wk, Ext.refl, Expr.eval, any_env_get_zero, any_env_get_succ] at hvdEq
        have hdHitMem : dHit ∈ d0.2.2.2.1 :=
          List.mem_of_mem_take (foldGetStep_e2e_some_mem _ _ _ hvdEq)
        simp only at hcopt
        obtain ⟨_, ⟨_, _, -, ⟨_, hd', -, hd'Supp, rfl⟩, rfl⟩, rfl⟩ := hcopt
        unfold drvSetInstsAndPausedE eLet at hd'Supp
        obtain ⟨_, ⟨vσ1, _, hvσ1, ⟨vinsts1, _, hvinsts1, -, rfl⟩, rfl⟩, hbody⟩ := hd'Supp
        have hvσ1' := suppE2E_pure_eq hvσ1 rfl
        dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ] at hvσ1'
        have hvσ1Eq : vσ1 = d0 := hvσ1'; subst hvσ1Eq
        have hlen := suppE2E_start_listSetE_len nInsts _ _ _ _ rfl hvinsts1
        have hvinsEq := suppE2E_pure_eq hvinsts1 rfl
        rw [suppE2E_pure_eq hbody rfl]
        dsimp only [Sum.elim, drvBase, drvCorrPrins, drvRevSpks, drvInsts, drvInstMeta, drvSt, drvB,
          v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ] at hlen ⊢
        refine ⟨rfl, hlen.trans_le (List.length_take_le' nInsts _), rfl, fun hDrv => ⟨hDrv.1, ?_, hDrv.2.2⟩⟩
        intro d hd
        rw [hvinsEq] at hd
        dsimp only [Computational.Proofs.E2E.Dsl.E2EStateRepr.listSetE, drvInsts, miSetGsE,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.miIdA,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.miIdB,
          Computational.Proofs.E2E.Dsl.E2EStateRepr.miSpkCoins, eLet, Expr.v0, Expr.v1, Expr.v2, v,
          Ext.wk, Ext.refl, Ext.step, Expr.eval, any_env_get_zero, any_env_get_succ] at hd
        rcases foldSetStep_e2e_mem _ _ _ _ hd with rfl | hdTake
        · exact hDrv.2.1 dHit hdHitMem
        · exact hDrv.2.1 d (List.mem_of_mem_take hdTake)

private theorem extSmStepC_supp_all (qStart nCorr nPrins : ℕ)
    (kE : Expr (e2eOps ℓ P C K decT encT) Γ .nat)
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (sqE : Expr (e2eOps ℓ P C K decT encT) Γ CryptoVerification.E2E.Costed.smQT)
    (ρ : Env Γ)
    {out : (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
      (e2eDrvStateTy S ℓ)).denote}
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hout : SuppC2E (Pt := Pt) (extSmStepC qStart nCorr nPrins kE σE sqE) ρ out) :
    out.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
      out.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
      out.2.2.2.2.2.1.length ≤ (σE.eval ρ).2.2.2.2.1.length ∧
      (E2EDrvShort (σE.eval ρ) → E2EDrvShort out.2) := by
  have hEarly : ∀ {Δ : List (Ty (e2eSig ℓ))} {ρ' : Env Δ}
      {eσ : Expr (e2eOps ℓ P C K decT encT) Δ (e2eDrvStateTy S ℓ)},
      SuppE2E (Pt := Pt) (.pair (.pair .none (.pair .none .none)) eσ) ρ' out →
      E2EPureExpr (Pt := Pt) eσ = true → eσ.eval ρ' = σE.eval ρ →
      out.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
        out.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
        out.2.2.2.2.2.1.length ≤ (σE.eval ρ).2.2.2.2.1.length ∧
        (E2EDrvShort (σE.eval ρ) → E2EDrvShort out.2) := by
    intro Δ ρ' eσ h heσ hEq
    obtain ⟨_, d', -, hd', rfl⟩ := h
    rw [suppE2E_eq_eval_of_pure eσ ρ' heσ hd', hEq]
    exact ⟨rfl, rfl, le_rfl, id⟩
  have hSetMeta : ∀ {Δ : List (Ty (e2eSig ℓ))} {ρ' : Env Δ}
      {eσ : Expr (e2eOps ℓ P C K decT encT) Δ (e2eDrvStateTy S ℓ)}
      {idxE : Expr (e2eOps ℓ P C K decT encT) Δ .nat}
      {valE : Expr (e2eOps ℓ P C K decT encT) Δ (e2eInstMetaTy S ℓ)}
      {d' : (e2eDrvStateTy S ℓ).denote},
      SuppE2E (Pt := Pt)
        (drvSetInstMetaE eσ
          (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.listSetE qStart
            (drvInstMeta eσ) idxE valE)) ρ' d' →
      E2EPureExpr (Pt := Pt) eσ = true → eσ.eval ρ' = σE.eval ρ →
      d'.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
        d'.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
        d'.2.2.2.2.1.length ≤ (σE.eval ρ).2.2.2.2.1.length ∧
        (E2EDrvShort (σE.eval ρ) → E2EDrvShort d') := by
    intro Δ ρ' eσ idxE valE d' hd' heσ hEq
    unfold drvSetInstMetaE eLet at hd'
    obtain ⟨_, ⟨vσ1, vm1, hvσ1, hvm1, rfl⟩, hbody⟩ := hd'
    have hvσ1Eq : vσ1 = σE.eval ρ := (suppE2E_eq_eval_of_pure eσ ρ' heσ hvσ1).trans hEq
    subst hvσ1Eq
    have hlen := suppE2E_start_listSetE_len qStart (drvInstMeta eσ) idxE valE ρ'
      (by simp [drvInstMeta, E2EPureExpr, heσ]) hvm1
    rw [suppE2E_eq_eval_of_pure _ _ rfl hbody]
    dsimp only [drvBase, drvCorrPrins, drvRevSpks, drvInsts, drvInstMeta, v, ext_refl_wk,
      ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ] at hlen ⊢
    rw [hEq] at hlen
    exact ⟨rfl, rfl, hlen.trans_le (List.length_take_le' qStart _), fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  unfold extSmStepC letV caseOptV bindV at hout
  obtain ⟨_, ⟨_, _, -, ⟨vσ, _, hvσ, -, rfl⟩, rfl⟩, vc1, -, h1⟩ := hout
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at h1
  cases vc1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨vd, -, h2⟩ := h1
    cases vd with
    | none => exact hEarly h2 rfl (by dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ])
    | some _ =>
        obtain ⟨vim, -, h3⟩ := h2
        cases vim with
        | none => exact hEarly h3 rfl (by dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ])
        | some _ =>
            obtain ⟨vc2, -, h4⟩ := h3
            cases vc2
            · simp only [Bool.false_eq_true, ↓reduceIte] at h4
              obtain ⟨vsq', -, h5⟩ := h4
              cases vsq' with
              | none => exact hEarly h5 rfl (by dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ])
              | some _ =>
                  obtain ⟨vsr, -, _, d', -, hd', rfl⟩ := h5
                  exact hSetMeta hd' rfl (by dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ])
            · simp only [↓reduceIte] at h4
              obtain ⟨_, d', -, hd', rfl⟩ := h4
              exact hSetMeta hd' rfl (by dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ])
  · simp only [↓reduceIte] at h1
    exact hEarly h1 rfl (by dsimp only [v, ext_refl_wk, ext_step_wk, Expr.eval, any_env_get_zero, any_env_get_succ])

private theorem prepLocalSmE2EE_supp_all (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) {out : (prepLocalSmOutTy S ℓ).denote}
    (hsupp : SuppE2E (Pt := Pt)
      (prepLocalSmE2EE (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        qStart nCorr nPrins) (.cons x .nil) out) :
    Sum.elim
      (fun p => p.2.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 ∧
        p.2.2.2.2.1 = x.1.2.2.2.1 ∧
        p.2.2.2.2.2.1.length ≤ x.1.2.2.2.2.1.length ∧
        (E2EDrvShort x.1 → E2EDrvShort p.2))
      (fun y => E2EDrvShort x.1 → E2EHdrShort y.2.2.1.2.1)
      out := by
  have hEarly : ∀ {Δ : List (Ty (e2eSig ℓ))} {ρ' : Env Δ}
      {eσ : Expr (e2eOps ℓ P C K decT encT) Δ (e2eDrvStateTy S ℓ)},
      SuppE2E (Pt := Pt)
        (.inl (.pair emptySmRespE eσ) :
          Expr (e2eOps ℓ P C K decT encT) Δ (prepLocalSmOutTy S ℓ)) ρ' out →
      E2EPureExpr (Pt := Pt) eσ = true → eσ.eval ρ' = x.1 →
      Sum.elim
        (fun p => p.2.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 ∧ p.2.2.2.2.1 = x.1.2.2.2.1 ∧
          p.2.2.2.2.2.1.length ≤ x.1.2.2.2.2.1.length ∧ (E2EDrvShort x.1 → E2EDrvShort p.2))
        (fun y => E2EDrvShort x.1 → E2EHdrShort y.2.2.1.2.1) out := by
    intro Δ ρ' eσ h heσ hEq
    obtain ⟨_, ⟨_, vd, -, hvd, rfl⟩, rfl⟩ := h
    dsimp only [Sum.elim]
    rw [suppE2E_eq_eval_of_pure eσ ρ' heσ hvd, hEq]
    exact ⟨rfl, rfl, le_rfl, id⟩
  unfold prepLocalSmE2EE at hsupp
  obtain ⟨vc1, -, h1⟩ := hsupp
  cases vc1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨vd, hvd, h2⟩ := h1
    cases vd with
    | none => exact hEarly h2 rfl rfl
    | some dHit =>
        have hvdEq := (suppE2E_pure_eq hvd rfl).symm
        dsimp only [Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE, Expr.v0, Expr.v1,
          Expr.v2, Expr.v3, Expr.eval, env_get_zero, env_get_succ, any_env_get_zero,
          any_env_get_succ] at hvdEq
        have hdHitMem : dHit ∈ x.1.2.2.2.1 :=
          List.mem_of_mem_take (foldGetStep_loc_some_mem _ _ _ hvdEq)
        obtain ⟨vim, -, h3⟩ := h2
        cases vim with
        | none => exact hEarly h3 rfl rfl
        | some _ =>
            obtain ⟨_, -, vc2, -, h4⟩ := h3
            cases vc2
            · simp only [Bool.false_eq_true, ↓reduceIte] at h4
              obtain ⟨vgs, -, h5⟩ := h4
              cases vgs with
              | none => exact hEarly h5 rfl rfl
              | some _ =>
                  obtain ⟨vqf, -, h6⟩ := h5
                  cases vqf with
                  | none => exact hEarly h6 rfl rfl
                  | some _ =>
                      rw [suppE2E_pure_eq h6 rfl]
                      dsimp only [Sum.elim, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
                        any_env_get_zero, any_env_get_succ]
                      exact fun hDrv => hDrv.2.1 dHit hdHitMem
            · simp only [↓reduceIte] at h4
              obtain ⟨_, ⟨_, _, -, ⟨vb, _, hvb, ⟨vcp, _, -, ⟨vadv, _, -,
                ⟨vi, _, hvi, ⟨vm, vt, hvm, hvt, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h4
              dsimp only [Sum.elim]
              have hvb' : vb = x.1.1 := suppE2E_pure_eq hvb rfl
              have hvi' : vi = x.1.2.2.2.1 := suppE2E_pure_eq hvi rfl
              have hvt' : vt = x.1.2.2.2.2.2 := suppE2E_pure_eq hvt rfl
              have hvmLen := suppE2E_local_listSetE_len qStart _ _ _ _ rfl hvm
              dsimp only [Expr.v3, Expr.eval, any_env_get_zero, any_env_get_succ] at hvmLen
              rw [hvb', hvi', hvt']
              exact ⟨rfl, rfl, hvmLen.trans_le (List.length_take_le' qStart _), fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  · simp only [↓reduceIte] at h1
    exact hEarly h1 rfl rfl

private theorem finishLocalSmE2EE_supp_all (qStart : ℕ)
    (x : (finishLocalSmInTy S ℓ).denote) {d' : (e2eDrvStateTy S ℓ).denote}
    (hsupp : SuppE2E (Pt := Pt)
      (finishLocalSmE2EE (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        qStart) (.cons x .nil) d') :
    d'.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 ∧
      d'.2.2.2.1.length = (x.1.2.2.2.1.take qStart).length ∧
      d'.2.2.2.2.1.length = (x.1.2.2.2.2.1.take qStart).length ∧
      (E2EDrvShort x.1 → E2EHdrShort x.2.2.1.1.2.1 → E2EDrvShort d') := by
  rw [suppE2E_pure_eq hsupp rfl]
  unfold finishLocalSmE2EE
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Env.get]
  refine ⟨rfl, local_listSetE_eval_len qStart _ _ _ _, local_listSetE_eval_len qStart _ _ _ _,
    fun hDrv hCtxHdr => ⟨hDrv.1, fun d hd => ?_, hDrv.2.2⟩⟩
  dsimp only [Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listSetE, Expr.v0, Expr.v1, Expr.v2,
    Expr.v3, Expr.eval, env_get_zero, env_get_succ] at hd
  rcases foldSetStep_loc_mem _ _ _ _ hd with rfl | hdTake
  · exact hCtxHdr
  · exact hDrv.2.1 d (List.mem_of_mem_take hdTake)

end DriverSubprograms

/-! ## §6. Lowered Subprograms, Public Bridges, & Unified 4-Phase Dispatcher -/

section LoweredSubprogramsAndPhases

theorem emptyDrvStateHaltedE_supp_all {S : Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt) (nInst : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (ρ : Env Γ) {d : (drvTy S ℓ Pt).denote}
    (hb : qFree (modelRawTbl ℓ Pt W MP) bE = true)
    (hd : SuppE (modelRawTbl ℓ Pt W MP) (emptyDrvStateHaltedE (S := S) bE) ρ d) :
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d.2.2.2.2.2.1 ∧
      DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst d ∧
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d.2.2.2.2.2.1 ∧
      E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d) := by
  have hqf : qFree (modelRawTbl ℓ Pt W MP) (emptyDrvStateHaltedE (S := S) bE) = true := by
    simp [emptyDrvStateHaltedE, qFree, hb]
  rw [suppE_eq_eval_of_qFree _ _ ρ hqf hd, drv_unlift_eq_self]
  simp only [emptyDrvStateHaltedE, Expr.eval, PrefixKeyLenInv, DrvInstClamps, PrefixKiRespLenInv,
    E2EDrvShort, E2EMirrorShort, E2EInstsHdrShort, E2EStShort, List.not_mem_nil, IsEmpty.forall_iff,
    List.length_nil, Nat.zero_le, and_self, implies_true]

theorem kiStepHaltedClampedC_supp_all {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt) (qStart : ℕ) (b : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (kqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) {vOut : (Ty.prod (e2eTargetGameCodec S ℓ Pt).R (drvTy S ℓ Pt)).denote}
    (hσ : qFree (modelRawTbl ℓ Pt W MP) σE = true)
    (hv : SuppC (modelRawTbl ℓ Pt W MP) (kiStepHaltedClampedC qStart b σE kqE) ρ vOut) :
    vOut.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
      vOut.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∧
      (PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σE.eval ρ).2.2.2.2.2.1 →
        PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) vOut.2.2.2.2.2.2.1) ∧
      (PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σE.eval ρ).2.2.2.2.2.1 →
        PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σE.eval ρ).2.2.2.2.2.1 →
        PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) vOut.2.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ 0 vOut.1) ∧
      (qFree (modelRawTbl ℓ Pt W MP) kqE = true →
        QBundleShort (S := S) (ℓ := ℓ) (Pt := Pt) (.inl (.inl (kqE.eval ρ))) →
        PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σE.eval ρ).2.2.2.2.2.1 →
        PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σE.eval ρ).2.2.2.2.2.1 →
        E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)) →
        E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2)) := by
  unfold kiStepHaltedClampedC at hv
  obtain ⟨r0, hr0, hvRet⟩ := hv
  have hvEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) _ _ rfl hvRet
  change vOut = (Sum.inl (Sum.inl r0.1), r0.2) at hvEq
  rw [hvEq]
  obtain ⟨vArg, ⟨vσ, vkq, hvσ, hvkq, rfl⟩, hBody⟩ := suppC_lift1Comp_sub MP _ _ ρ hr0
  rw [suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) σE ρ hσ hvσ] at hBody
  obtain ⟨d0, hd0Eq⟩ : ∃ d0 : (e2eDrvStateTy S ℓ).denote,
      unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ) = d0 := ⟨_, rfl⟩
  obtain ⟨kr0, hkr0Eq⟩ : ∃ kr0 : (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)).denote,
      unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)) r0.1 = kr0 := ⟨_, rfl⟩
  obtain ⟨d1, hd1Eq⟩ : ∃ d1 : (e2eDrvStateTy S ℓ).denote,
      unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) r0.2 = d1 := ⟨_, rfl⟩
  have hArgUnlift :
      unliftVal (Pt := Pt)
        (t := .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S))
        (σE.eval ρ, vkq) =
      (d0, unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) vkq) :=
    (unliftVal_prod_eta (Pt := Pt) (σE.eval ρ) vkq).trans (congrArg (fun x => (x, _)) hd0Eq)
  have hr0Unlift :
      unliftVal (Pt := Pt)
        (t := .prod (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)) (e2eDrvStateTy S ℓ)) r0 =
      (kr0, d1) :=
    (unliftVal_prod_eta (Pt := Pt) r0.1 r0.2).trans (Prod.ext hkr0Eq hd1Eq)
  rw [hArgUnlift, hr0Unlift] at hBody
  have hkrLift : liftVal (Pt := Pt)
      (t := CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)) kr0 = r0.1 := by
    rw [← hkr0Eq]
    exact liftVal_unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)) r0.1
  have hCore :
      d1.2.2.2.1 = d0.2.2.2.1 ∧
      d1.2.2.2.2.1 = d0.2.2.2.2.1 ∧
      E2EStStepDelta d0.2.2.2.2.2.1 d1.2.2.2.2.2.1 kr0
        (E2EBundleShortKQ (S := S) (ℓ := ℓ)
          (unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) vkq)) ∧
      (E2EBundleShortKQ (S := S) (ℓ := ℓ)
          (unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.keyIndQT S) vkq) →
        E2EKeyLenInv d0.2.2.2.2.2.1 → E2EKiRespLenInv d0.2.2.2.2.2.1 →
        E2EDrvShort d0 → E2EDrvShort d1) := by
    unfold kiStepBodyClampedC at hBody
    obtain ⟨vc, -, hite⟩ := hBody
    cases vc
    · simp only [Bool.false_eq_true, ↓reduceIte] at hite
      have hEq := suppE2E_eq_eval_of_pure _ _ rfl hite
      dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hEq
      have hkrEq0 : kr0 = .inl () := congrArg Prod.fst hEq
      have hd1Eq0 : d1 = d0 := congrArg Prod.snd hEq
      rw [hkrEq0, hd1Eq0]
      exact ⟨rfl, rfl, e2eStStepDelta_noop, fun _ _ _ hD => hD⟩
    · simp only [↓reduceIte] at hite
      obtain ⟨krSt, hStep, vkr, d1', hvkr, hMir, hEq⟩ := hite
      have hvkrEq : vkr = krSt.1 := suppE2E_eq_eval_of_pure _ _ rfl hvkr
      have hkrEq1 : kr0 = vkr := congrArg Prod.fst hEq
      have hd1' : d1 = d1' := congrArg Prod.snd hEq
      have hTail := bhE2EMirrorE_supp_tail _ _ _ _ rfl hMir
      dsimp only [drvSetStE, Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ] at hTail
      have hDelta := pqxdh1KeyRealStepClampedC_supp_delta hStep rfl rfl
      dsimp only [drvSt, Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ] at hDelta
      rw [hd1', hkrEq1, hvkrEq]
      refine ⟨congrArg (fun p => p.1) hTail, congrArg (fun p => p.2.1) hTail,
        (congrArg (fun p => p.2.2.1) hTail).symm ▸ hDelta, fun hB hK hKi hD => ?_⟩
      have hMirShort := bhE2EMirrorE_supp_short _ _ _ _ hMir rfl rfl rfl
        (by dsimp only [drvSetStE, Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ]; exact hD.1)
        (by dsimp only [Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ]; exact hB)
        (by dsimp only [Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ]; exact hDelta.2.2.1 hK hKi)
      exact ⟨hMirShort.1, (congrArg (fun p => p.1) hTail).symm ▸ hD.2.1,
        (congrArg (fun p => p.2.2.1) hTail).symm ▸ hDelta.2.2.2 hB hK hKi hD.2.2⟩
  obtain ⟨hI0, hM0, hDelta, hDrvS⟩ := hCore
  have hd0S : d0 = σE.eval ρ := hd0Eq.symm.trans (drv_unlift_eq_self (σE.eval ρ))
  have hd1S : d1 = r0.2 := hd1Eq.symm.trans (drv_unlift_eq_self r0.2)
  refine ⟨by rw [← hd1S, ← hd0S]; exact hI0,
    by rw [← hd1S, ← hd0S]; exact hM0,
    fun hK => by
      rw [prefixKeyLenInv_iff_unlift, hd1Eq]
      exact hDelta.1 (hd0Eq ▸ (prefixKeyLenInv_iff_unlift _).mp hK),
    fun hK hKi => ?_,
    fun hqk hQB hK hKi hD => ?_⟩
  · have hK0 : E2EKeyLenInv d0.2.2.2.2.2.1 := hd0Eq ▸ (prefixKeyLenInv_iff_unlift _).mp hK
    have hKi0 : E2EKiRespLenInv d0.2.2.2.2.2.1 := hd0Eq ▸ (prefixKiRespLenInv_drv_iff_unlift _).mp hKi
    refine ⟨by rw [prefixKiRespLenInv_drv_iff_unlift, hd1Eq]; exact hDelta.2.1 hKi0, ?_⟩
    dsimp only [PrefixHandleAnsPost]; rw [← hkrLift]
    exact encode_keyIndRdec_liftVal_le (hDelta.2.2.1 hK0 hKi0)
  · have hvkqEq : vkq = kqE.eval ρ := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) kqE ρ hqk hvkq
    subst vkq
    dsimp only [QBundleShort] at hQB
    rw [hd1Eq]
    exact hDrvS hQB (hd0Eq ▸ (prefixKeyLenInv_iff_unlift _).mp hK)
      (hd0Eq ▸ (prefixKiRespLenInv_drv_iff_unlift _).mp hKi) (hd0Eq ▸ hD)

private theorem localStartBodyClampedC_supp_all {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {S : Setup} {ℓ : ℕ} (b : QueryBudget) (qStart : ℕ) (bm : Bool)
    (d0 : (e2eDrvStateTy S ℓ).denote)
    (sid0 : (CryptoVerification.E2E.Costed.sidT S).denote)
    {out : (Ty.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
      (.opt CryptoVerification.E2E.Costed.BV256)).denote}
    (hBody : SuppC2E (Pt := Pt)
      (localStartBodyClampedC (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (Pt := Pt) b qStart bm) (.cons (d0, sid0) .nil) out) :
    let nInst := min qStart (min b.q_total S.N_send_tot)
    (E2EKeyLenInv d0.2.2.2.2.2.1 → E2EKeyLenInv out.1.2.2.2.2.2.2.1) ∧
    (out.1.2.2.2.2.1 = d0.2.2.2.1 ∧ out.1.2.2.2.2.2.1 = d0.2.2.2.2.1 ∨
      out.1.2.2.2.2.1.length ≤ nInst + 1 ∧ out.1.2.2.2.2.2.1.length ≤ nInst + 1) ∧
    (E2EKiRespLenInv d0.2.2.2.2.2.1 → E2EKiRespLenInv out.1.2.2.2.2.2.2.1) ∧
    (E2EKeyLenInv d0.2.2.2.2.2.1 → E2EKiRespLenInv d0.2.2.2.2.2.1 →
      E2EDrvShort d0 → E2EDrvShort out.1.2) := by
  intro nInst
  unfold localStartBodyClampedC at hBody
  obtain ⟨vp, -, hcp⟩ := hBody
  cases vp with
  | none =>
      have hEq := suppE2E_eq_eval_of_pure _ _ rfl hcp
      dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hEq
      rw [hEq]
      exact ⟨id, Or.inl ⟨rfl, rfl⟩, id, fun _ _ hD => hD⟩
  | some _ =>
      obtain ⟨r1, hr1, bCond, -, hBranch⟩ := hcp
      cases bCond with
      | true =>
          obtain ⟨r2, hr2, _, -, rSpk, hrSpk, hRetB⟩ := hBranch
          obtain ⟨vrSpk, _, hvrSpk, -, hEqB⟩ := hRetB
          have hvrEq : vrSpk = rSpk := hvrSpk
          rw [hEqB, hvrEq]
          dsimp only
          unfold finishStartSpkC at hrSpk
          obtain ⟨hStSpk, hLenSpk, hMirSpk⟩ := finishStartSpkGenE_supp_all nInst b.q_total
            (min b.q_total S.N_spk_tot) b.q_total b.q_total _ _ _ _ rfl hrSpk
          dsimp only [drvSetStE, Expr.eval, any_env_get_zero, any_env_get_succ] at hStSpk hLenSpk hMirSpk
          have hD1 := pqxdhTestStepC_supp_delta hr1 rfl
          dsimp only [drvSt, Expr.eval, any_env_get_zero, any_env_get_succ] at hD1
          have hD2 := pqxdhRevealSpkStepC_supp_delta hr2 rfl
          dsimp only [Expr.eval, any_env_get_zero] at hD2
          refine ⟨fun hK => hStSpk.symm ▸ hD2.1 (hD1.1 hK), hLenSpk,
            fun hKi => hStSpk.symm ▸ hD2.2.1 (hD1.2.1 hKi),
            fun hK hKi hD => ?_⟩
          obtain ⟨hM', hI'⟩ := hMirSpk hD.1 hD.2.1
          have hK1 := hD1.1 hK
          have hKi1 := hD1.2.1 hKi
          have hSt1 := hD1.2.2.2 trivial hK hKi hD.2.2
          exact ⟨hM', hI', hStSpk.symm ▸ hD2.2.2.2 trivial hK1 hKi1 hSt1⟩
      | false =>
          have hEq := suppE2E_eq_eval_of_pure _ _ rfl hBranch
          dsimp only [drvSetStE, Expr.eval, any_env_get_zero, any_env_get_succ] at hEq
          rw [hEq]
          have hD1 := pqxdhTestStepC_supp_delta hr1 rfl
          dsimp only [drvSt, Expr.eval, any_env_get_zero, any_env_get_succ] at hD1
          exact ⟨hD1.1, Or.inl ⟨rfl, rfl⟩, hD1.2.1,
            fun hK hKi hD => ⟨hD.1, hD.2.1, hD1.2.2.2 trivial hK hKi hD.2.2⟩⟩

theorem localStartHaltedClampedC_supp_all {S : Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart : ℕ)
    (bm : Bool) (m : ℕ) (hm : min qStart (min b.q_total S.N_send_tot) ≤ m)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (sidT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ)
    {vOut : (Ty.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote}
    (hσH : qFree (modelRawTbl ℓ Pt W MP) σHE = true)
    (hv : SuppC (modelRawTbl ℓ Pt W MP) (localStartHaltedClampedC b qStart bm σHE sidE) ρ vOut) :
    (PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 →
      PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) vOut.2.1.2.2.2.2.2.1) ∧
    (PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) m (σHE.eval ρ) →
      PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) m vOut.2) ∧
    (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 →
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) vOut.2.1.2.2.2.2.2.1) ∧
    (PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 →
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 →
      E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1) →
      E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2.1)) := by
  set nInst := min qStart (min b.q_total S.N_send_tot)
  unfold localStartHaltedClampedC at hv
  obtain ⟨_, ⟨vσH, vsid, hvσH, -, rfl⟩, rBody, hrBody, hvRet⟩ := hv
  have hvσHEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) σHE ρ hσH hvσH; subst hvσHEq
  obtain ⟨vArg, ⟨va1, va2, hva1, -, rfl⟩, hBody⟩ := suppC_lift1Comp_sub MP _ _ _ hrBody
  have hva1Eq : va1 = (σHE.eval ρ).1 := suppE_eq_eval_of_qFree _ _ _ rfl hva1; subst hva1Eq
  rw [unliftVal_prod_eta] at hBody
  set d0 := unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1
  obtain ⟨vIdx, _, hvIdx, ⟨vdOut, vshOut, hvdOut, hvshOut, rfl⟩, rfl⟩ := hvRet
  have hvdOutEq : vdOut = rBody.1.2 := suppE_eq_eval_of_qFree _ _ _ rfl hvdOut; subst hvdOutEq
  have hd1Eq : unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) rBody.1.2 =
      (unliftVal (Pt := Pt) rBody).1.2 := by rw [unliftVal_prod_fst, unliftVal_prod_snd]
  have hshLen : vshOut.length ≤ (σHE.eval ρ).2.length ∨ vshOut.length ≤ nInst + 1 := by
    obtain ⟨vc1, -, hc1⟩ := hvshOut
    cases vc1 with
    | none =>
        have hEq := suppE_eq_eval_of_qFree _ _ _ rfl hc1
        dsimp only [Expr.eval, any_env_get_zero, any_env_get_succ] at hEq
        exact Or.inl (by rw [hEq])
    | some _ =>
        obtain ⟨vc2, -, hc2⟩ := hc1
        cases vc2 with
        | none =>
            have hEq := suppE_eq_eval_of_qFree _ _ _ rfl hc2
            dsimp only [Expr.eval, any_env_get_zero, any_env_get_succ] at hEq
            exact Or.inl (by rw [hEq])
        | some _ =>
            obtain ⟨_, _, -, -, hsnoc⟩ := hc2; rw [hsnoc]
            exact Or.inr (List.length_take_le _ _)
  obtain ⟨hK', hLen', hKi', hShort'⟩ := localStartBodyClampedC_supp_all b qStart bm d0 _ hBody
  refine ⟨fun hK => by rw [prefixKeyLenInv_iff_unlift, hd1Eq]; exact hK' ((prefixKeyLenInv_iff_unlift _).mp hK),
    fun ⟨hI, hM, hS⟩ => ?_,
    fun hKi => by
      rw [prefixKiRespLenInv_drv_iff_unlift, hd1Eq]
      exact hKi' ((prefixKiRespLenInv_drv_iff_unlift _).mp hKi),
    fun hK hKi hD => by
      rw [hd1Eq]
      exact hShort' ((prefixKeyLenInv_iff_unlift _).mp hK) ((prefixKiRespLenInv_drv_iff_unlift _).mp hKi) hD⟩
  have hIM : DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) m rBody.1.2 := by
    rw [drvInstClamps_iff_unlift, hd1Eq]
    obtain ⟨hI0, hM0⟩ := (drvInstClamps_iff_unlift m (σHE.eval ρ).1).mp ⟨hI, hM⟩
    rcases hLen' with ⟨e1, e2⟩ | ⟨l1, l2⟩
    · exact ⟨e1.symm ▸ hI0, e2.symm ▸ hM0⟩
    · exact ⟨Nat.le_trans l1 (Nat.add_le_add_right hm 1), Nat.le_trans l2 (Nat.add_le_add_right hm 1)⟩
  have hS' : vshOut.length ≤ m + 1 := by
    rcases hshLen with hle | hle
    · exact Nat.le_trans hle hS
    · exact Nat.le_trans hle (Nat.add_le_add_right hm 1)
  exact ⟨hIM.1, hIM.2, hS'⟩

theorem promoteSlotKHaltedC_supp_all {S : Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt) (qStart nInst : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (ρ : Env Γ)
    {vOut : (Ty.sum (.prod (.opt .nat) (drvTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy S ℓ Pt)))).denote}
    (hσ : qFree (modelRawTbl ℓ Pt W MP) σE = true)
    (hv : SuppC (modelRawTbl ℓ Pt W MP) (promoteSlotKHaltedC qStart kE idxOptE σE) ρ vOut) :
    let d' : (drvTy S ℓ Pt).denote := Sum.elim (fun p => p.2) (fun p => p.2.2) vOut
    d'.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
      (DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst (σE.eval ρ) →
        DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst d') ∧
      (E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)) →
        E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d')) := by
  intro d'
  unfold promoteSlotKHaltedC at hv
  obtain ⟨_, ⟨vk, _, -, ⟨vidx, vσ, -, hvσ, rfl⟩, rfl⟩, hBody⟩ := suppC_lift1Comp_sub MP _ _ ρ hv
  rw [suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) σE ρ hσ hvσ] at hBody
  have hArgEq : unliftVal (Pt := Pt)
      (t := .prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))) (vk, (vidx, σE.eval ρ)) =
      (unliftVal (Pt := Pt) (t := .nat) vk,
        (unliftVal (Pt := Pt) (t := .opt .nat) vidx,
          unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ))) :=
    (unliftVal_prod_eta (Pt := Pt) (a := .nat) (b := .prod (.opt .nat) (e2eDrvStateTy S ℓ))
      vk (vidx, σE.eval ρ)).trans
      (congrArg _ (unliftVal_prod_eta (Pt := Pt) (a := .opt .nat) (b := e2eDrvStateTy S ℓ)
        vidx (σE.eval ρ)))
  rw [hArgEq] at hBody
  obtain ⟨hSt, hI, hM, hShort⟩ := promoteSlotKE_supp_all qStart _ _ _ _ rfl hBody
  have hd'Unlift :
      unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d' =
        Sum.elim (fun p => p.2) (fun p => p.2.2)
          (unliftVal (Pt := Pt)
            (t := .sum (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
              (.prod CryptoVerification.E2E.Costed.prefixCtxT
                (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))) vOut) := by
    let tOut : Ty (e2eSig ℓ) := .sum (.prod (.opt .nat) (e2eDrvStateTy S ℓ))
      (.prod CryptoVerification.E2E.Costed.prefixCtxT (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
    have hvLift := liftVal_unliftVal (Pt := Pt) (t := tOut) vOut
    rcases hSum : unliftVal (Pt := Pt) (t := tOut) vOut with ⟨idx0, d0'⟩ | ⟨ctx0, idx0, d0'⟩
    · rw [hSum] at hvLift
      have hvOutEq : vOut = .inl (liftVal idx0, liftVal d0') := hvLift.symm
      dsimp only [d']; rw [hvOutEq]; exact unliftVal_liftVal (Pt := Pt) d0'
    · rw [hSum] at hvLift
      have hvOutEq : vOut = .inr (liftVal ctx0, (liftVal idx0, liftVal d0')) := hvLift.symm
      dsimp only [d']; rw [hvOutEq]; exact unliftVal_liftVal (Pt := Pt) d0'
  refine ⟨?_, fun hC => ?_, fun hD => hd'Unlift.symm ▸ hShort hD⟩
  · have h1 := drv_unlift_eq_self d'; have h2 := drv_unlift_eq_self (σE.eval ρ)
    rw [← h1, ← h2, hd'Unlift]; exact hSt
  · rw [drvInstClamps_iff_unlift, hd'Unlift]
    obtain ⟨hI0, hM0⟩ := (drvInstClamps_iff_unlift nInst (σE.eval ρ)).mp hC
    exact ⟨Nat.le_trans hI hI0, hM.symm ▸ hM0⟩

theorem extSmStepHaltedC_supp_all {S : Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart nInst : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (sqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (smQT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ)
    {vOut : (Ty.prod (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT) (drvTy S ℓ Pt)).denote}
    (hσ : qFree (modelRawTbl ℓ Pt W MP) σE = true)
    (hv : SuppC (modelRawTbl ℓ Pt W MP) (extSmStepHaltedC b qStart kE σE sqE) ρ vOut) :
    vOut.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
      (DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst (σE.eval ρ) →
        DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst vOut.2) ∧
      (E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)) →
        E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2)) := by
  unfold extSmStepHaltedC at hv
  obtain ⟨_, ⟨vk, _, -, ⟨vσ, vsq, hvσ, -, rfl⟩, rfl⟩, hBody⟩ := suppC_lift1Comp_sub MP _ _ ρ hv
  rw [suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) σE ρ hσ hvσ] at hBody
  have hArgEq : unliftVal (Pt := Pt)
      (t := .prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT))
        (vk, (σE.eval ρ, vsq)) =
      (unliftVal (Pt := Pt) (t := .nat) vk,
        (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ),
          unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.smQT) vsq)) :=
    (unliftVal_prod_eta (Pt := Pt) (a := .nat)
      (b := .prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)
      vk (σE.eval ρ, vsq)).trans
      (congrArg _ (unliftVal_prod_eta (Pt := Pt) (a := e2eDrvStateTy S ℓ)
        (b := CryptoVerification.E2E.Costed.smQT) (σE.eval ρ) vsq))
  rw [hArgEq] at hBody
  obtain ⟨hSt, hI, hM, hShort⟩ := extSmStepC_supp_all qStart b.q_total b.q_total _ _ _ _ rfl hBody
  have hdEq : unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2 =
      (unliftVal (Pt := Pt)
        (t := .prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
          (e2eDrvStateTy S ℓ)) vOut).2 :=
    (unliftVal_prod_snd (Pt := Pt)
      (a := CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
      (b := e2eDrvStateTy S ℓ) vOut).symm
  refine ⟨?_, fun hC => ?_, fun hD => hdEq.symm ▸ hShort hD⟩
  · have h1 := drv_unlift_eq_self vOut.2; have h2 := drv_unlift_eq_self (σE.eval ρ)
    rw [← h1, ← h2, hdEq]; exact hSt
  · rw [drvInstClamps_iff_unlift, hdEq]
    obtain ⟨hI0, hM0⟩ := (drvInstClamps_iff_unlift nInst (σE.eval ρ)).mp hC
    exact ⟨hI.symm ▸ hI0, Nat.le_trans hM hM0⟩

theorem haltedStepLocalSmGenC_supp_all {S : Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
    (ops : HaltedDrStepOps ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (hApp : ∀ {a b' Γ'} (f : Expr _ [a] b') (argE : Expr _ Γ' _),
      ops.appLiftE f argE = appLiftE f argE)
    (hSet : ∀ {Γ' t'} K (lE : Expr _ Γ' (.list t')) iE xE,
      ops.listSetE K lE iE xE = atomicListSetE K lE iE xE)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : QueryBudget) (qStart qInst qep nInst : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ)
    {vOut : (Ty.prod (atomicSmRT ℓ Pt) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote}
    (hσH : qFree (modelRawTbl ℓ Pt W MP) σHE = true)
    (hv : SuppC (modelRawTbl ℓ Pt W MP)
      (haltedStepLocalSmGenC ops I₀ hsmp b qStart qInst qep σHE idxE sqE) ρ vOut) :
    vOut.2.1.2.2.2.2.2.1 = (σHE.eval ρ).1.2.2.2.2.2.1 ∧
      (PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst (σHE.eval ρ) →
        PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst vOut.2) ∧
      (E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1) →
        E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vOut.2.1)) := by
  set K := min qStart (min b.q_total S.N_send_tot)
  unfold haltedStepLocalSmGenC at hv
  obtain ⟨_, ⟨vσH, vRest, hvσH, -, rfl⟩, vPrep, hvPrep, vcSum, hvcSum, hcs⟩ := hv
  have hvσHEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) σHE ρ hσH hvσH; subst vσH
  rw [hApp] at hvPrep
  obtain ⟨vPrepArg, hvPrepArg, hPrepSupp⟩ := suppE_appLiftE_sub MP _ _ _ hvPrep
  have hvPrepArgEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) _ _ rfl hvPrepArg; subst vPrepArg
  have hvcSumEq : vcSum = vPrep := hvcSum; subst vcSum
  dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hPrepSupp
  let xPrep : (prepLocalSmInTy S ℓ).denote :=
    unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) ((σHE.eval ρ).1, vRest)
  have hxPrep1 : xPrep.1 = unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1 :=
    unliftVal_prod_fst (Pt := Pt) (a := e2eDrvStateTy S ℓ)
      (b := .prod .nat CryptoVerification.E2E.Costed.smQT) ((σHE.eval ρ).1, vRest)
  cases hSum : vPrep with
  | inl x =>
      have hInl := unliftVal_sum_inl_iff (Pt := Pt) vPrep x hSum
      rw [hSum] at hcs; rw [hInl] at hPrepSupp
      have hvOutEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) _ _ rfl hcs
      dsimp only [Expr.v0, Expr.v2, Expr.eval, any_env_get_zero, any_env_get_succ] at hvOutEq
      rw [hvOutEq]
      obtain ⟨hSt, hInsts, hMetas, hShort⟩ := prepLocalSmE2EE_supp_all K b.q_total b.q_total xPrep hPrepSupp
      have hx2Unlift : unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) x.2 = (unliftVal (Pt := Pt) x).2 :=
        (unliftVal_prod_snd x).symm
      refine ⟨?_, fun ⟨hI, hM, hS⟩ => ?_, fun hD => hx2Unlift.symm ▸ hShort (hxPrep1.symm ▸ hD)⟩
      · have h1 := drv_unlift_eq_self x.2; have h2 := drv_unlift_eq_self (σHE.eval ρ).1
        rw [← h1, ← h2, hx2Unlift, hSt, hxPrep1]
      · have hDM : DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst x.2 := by
          rw [drvInstClamps_iff_unlift, hx2Unlift]
          obtain ⟨hI0, hM0⟩ := (drvInstClamps_iff_unlift nInst (σHE.eval ρ).1).mp ⟨hI, hM⟩
          rw [hxPrep1] at hInsts hMetas
          exact ⟨hInsts.symm ▸ hI0, Nat.le_trans hMetas hM0⟩
        exact ⟨hDM.1, hDM.2, hS⟩
  | inr y =>
      have hInr := unliftVal_sum_inr_iff (Pt := Pt) vPrep y hSum
      rw [hSum] at hcs; rw [hInr] at hPrepSupp
      have hCtxHdrOf := prepLocalSmE2EE_supp_all K b.q_total b.q_total xPrep hPrepSupp
      change E2EDrvShort xPrep.1 → E2EHdrShort (unliftVal (Pt := Pt) y).2.2.1.2.1 at hCtxHdrOf
      obtain ⟨_, -, vStep, -, _, _, -, ⟨vdFin, vshFin, hvdFin, hvshFin, rfl⟩, rfl⟩ := hcs
      rw [hApp] at hvdFin; rw [hSet] at hvshFin
      obtain ⟨vFinArg, hvFinArg, hFinSupp⟩ := suppE_appLiftE_sub MP _ _ _ hvdFin
      have hvFinArgEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt W MP) _ _ rfl hvFinArg; subst vFinArg
      dsimp only [Expr.v0, Expr.v2, Expr.v4, Expr.eval, any_env_get_zero, any_env_get_succ] at hFinSupp
      let xFin : (finishLocalSmInTy S ℓ).denote :=
        unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ)
          ((σHE.eval ρ).1, (vRest.1, (y.2.2, (y.2.1, (vStep.1, vStep.2.1)))))
      have hxFin1 : xFin.1 = unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σHE.eval ρ).1 :=
        unliftVal_prod_fst (Pt := Pt) (a := e2eDrvStateTy S ℓ)
          (b := .prod .nat (.prod (prepLocalSmCtxTy S ℓ)
            (.prod CryptoVerification.E2E.Costed.smQT
              (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
                (e2eGsTy ℓ)))))
          ((σHE.eval ρ).1, (vRest.1, (y.2.2, (y.2.1, (vStep.1, vStep.2.1)))))
      have hxFinCtx : xFin.2.2.1.1 = (unliftVal (Pt := Pt) y).2.2.1 := by
        have h1 := unliftVal_prod_snd (Pt := Pt) (a := e2eDrvStateTy S ℓ)
          (b := .prod .nat (.prod (prepLocalSmCtxTy S ℓ)
            (.prod CryptoVerification.E2E.Costed.smQT
              (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
                (e2eGsTy ℓ)))))
          ((σHE.eval ρ).1, (vRest.1, (y.2.2, (y.2.1, (vStep.1, vStep.2.1)))))
        have h2 := unliftVal_prod_snd (Pt := Pt) (a := .nat)
          (b := .prod (prepLocalSmCtxTy S ℓ)
            (.prod CryptoVerification.E2E.Costed.smQT
              (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
                (e2eGsTy ℓ))))
          (vRest.1, (y.2.2, (y.2.1, (vStep.1, vStep.2.1))))
        have h3 := unliftVal_prod_fst (Pt := Pt) (a := prepLocalSmCtxTy S ℓ)
          (b := .prod CryptoVerification.E2E.Costed.smQT
            (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
              (e2eGsTy ℓ)))
          (y.2.2, (y.2.1, (vStep.1, vStep.2.1)))
        have h4 := unliftVal_prod_fst (Pt := Pt) (a := e2eModelInstTy S ℓ)
          (b := .prod (e2eInstMetaTy S ℓ) .bool) y.2.2
        have hy1 := unliftVal_prod_snd (Pt := Pt) (a := e2eGsTy ℓ)
          (b := .prod CryptoVerification.E2E.Costed.smQT (prepLocalSmCtxTy S ℓ)) y
        have hy2 := unliftVal_prod_snd (Pt := Pt) (a := CryptoVerification.E2E.Costed.smQT)
          (b := prepLocalSmCtxTy S ℓ) y.2
        change (unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ)
          ((σHE.eval ρ).1, (vRest.1, (y.2.2, (y.2.1, (vStep.1, vStep.2.1)))))).2.2.1.1 = _
        rw [h1, h2, h3, h4, hy1, hy2, h4]
      obtain ⟨hSt, hI1, hM1, hFinShort⟩ := finishLocalSmE2EE_supp_all K xFin
        (d' := unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vdFin) hFinSupp
      have hshLen := suppE_atomicListSetE_len (modelRawTbl ℓ Pt W MP) K
        (.snd (.fst .v4)) (.fst (.snd .v4)) (.snd (.snd .v0)) _ rfl hvshFin
      dsimp only [Expr.v4, Expr.eval, any_env_get_zero, any_env_get_succ] at hshLen
      refine ⟨?_, fun ⟨hI, hM, hS⟩ => ?_, fun hD =>
        hFinShort (hxFin1.symm ▸ hD) (hxFinCtx.symm ▸ hCtxHdrOf (hxPrep1.symm ▸ hD))⟩
      · have h1 := drv_unlift_eq_self vdFin; have h2 := drv_unlift_eq_self (σHE.eval ρ).1
        rw [← h1, ← h2, hSt, hxFin1]
      · have hDM : DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst vdFin := by
          rw [drvInstClamps_iff_unlift]
          obtain ⟨hI0, hM0⟩ := (drvInstClamps_iff_unlift nInst (σHE.eval ρ).1).mp ⟨hI, hM⟩
          rw [hxFin1] at hI1 hM1
          exact ⟨Nat.le_trans (hI1.trans_le (List.length_take_le' K _)) hI0,
            Nat.le_trans (hM1.trans_le (List.length_take_le' K _)) hM0⟩
        exact ⟨hDM.1, hDM.2, Nat.le_trans (hshLen.trans_le (List.length_take_le' K _)) hS⟩

-- Public bridges matching the exact signatures expected by StartSem / PreClosed / PostClosed / ReachSOKDClose

theorem localStartHaltedClampedC_pres_keyLen_and_clamps {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (bm : Bool) (m : ℕ)
    (hm : min qStart (min b.q_total S.N_send_tot) ≤ m)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (sidT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ)
    (hσH : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl) :
    ∀ vOut ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (localStartHaltedClampedC b qStart bm σHE sidE)) ρ),
      (PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 →
        PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) vOut.2.1.2.2.2.2.2.1) ∧
      (PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) m (σHE.eval ρ) →
        PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) m vOut.2) := by
  intro _ hv
  obtain ⟨hK, hC, _, _⟩ := localStartHaltedClampedC_supp_all MP b qStart bm m hm σHE sidE ρ hσH
    (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hv)
  exact ⟨hK, hC⟩

theorem localStartHaltedClampedC_pres_kiRespLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (bm : Bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσH : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl)
    {P : Env Γ → Prop}
    (hKi : ∀ ρ, P ρ → PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1) :
    PSuppNF ℓ Pt MP w hw0 A P
      (localStartHaltedClampedC b qStart bm σHE sidE)
      (fun _ y => PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1) :=
  fun ρ hp _ hv =>
    (localStartHaltedClampedC_supp_all MP b qStart bm _ le_rfl σHE sidE ρ hσH
      (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hv)).2.2.1
      (hKi ρ hp)

theorem kiStepHaltedClampedC_prefixSem_anyA {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {b : QueryBudget} {qStart u u' : ℕ} (hu : u ≤ u')
    (b_on : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl)
    {P : Env Γ → Prop}
    (hPre : ∀ ρ, P ρ →
      PrefixStateSem S ℓ b qStart u (σHE.eval ρ) ∧
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 ∧
      KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w hw0 A P
      (kiStepHaltedClampedC qStart b_on (.fst σHE) kqE)
      (fun ρ y =>
        y.2.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1 ∧
        PrefixStateSem S ℓ b qStart u' (y.2, (σHE.eval ρ).2) ∧
        PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.2.2.2.2.2.1 ∧
        KindGsInv S ℓ (y.2, (σHE.eval ρ).2) ∧
        PrefixHandleAnsPost ℓ u' y.1) := by
  intro ρ hp y hy
  obtain ⟨hSem, hKi, hGs⟩ := hPre ρ hp
  have hSupp := gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hy
  obtain ⟨hInstEq, hMetaEq, hKeyStep, hKiAns, _⟩ :=
    kiStepHaltedClampedC_supp_all MP qStart b_on (.fst σHE) kqE ρ hqfS hSupp
  have hKey' := hKeyStep hSem.1
  obtain ⟨hKi', hAns0⟩ := hKiAns hSem.1 hKi
  dsimp only [Expr.eval] at hInstEq hMetaEq
  have hSemMono := prefixStateSem_mono hu hSem
  have hSem' : PrefixStateSem S ℓ b qStart u' (y.2, (σHE.eval ρ).2) :=
    ⟨hKey', hInstEq ▸ hSemMono.2.1,
     ⟨hInstEq ▸ hSemMono.2.2.1.1, hMetaEq ▸ hSemMono.2.2.1.2.1, hSemMono.2.2.1.2.2⟩,
     hSemMono.2.2.2⟩
  have hGs' : KindGsInv S ℓ (y.2, (σHE.eval ρ).2) := by
    unfold KindGsInv at hGs ⊢; dsimp only; rwa [hInstEq]
  have hAns' : PrefixHandleAnsPost ℓ u' y.1 := by
    rcases y with ⟨r, d'⟩
    rcases r with (kr | idx?) | a
    · exact hAns0
    · exfalso
      obtain ⟨r0, _, hvRet⟩ := hSupp
      have hvEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) _ _ rfl hvRet
      change (Sum.inl (Sum.inr idx?), d') = (Sum.inl (Sum.inl r0.1), r0.2) at hvEq
      injection hvEq with hInl; injection hInl with hSum; cases hSum
    · exfalso
      obtain ⟨r0, _, hvRet⟩ := hSupp
      have hvEq := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) _ _ rfl hvRet
      change (Sum.inr a, d') = (Sum.inl (Sum.inl r0.1), r0.2) at hvEq
      injection hvEq with hSum; cases hSum
  exact ⟨hInstEq, hSem', hKi', hGs', hAns'⟩

private theorem lowerPrefixOpC_bind_wireEval {Pt : Type} [BitCodec Pt]
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a)
    (k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b) (ρ : Env Γ) :
    wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (.bind c k)) ρ =
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ >>=
        fun x => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 k) (.cons x ρ)) := rfl

private theorem PSuppNF.bind_step {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a}
    {k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : PSuppNF ℓ Pt MP w hw0 A P c Ra)
    (hk : ∀ (ρ : Env Γ) (x : a.denote), P ρ → Ra ρ x →
      PSuppNF ℓ Pt MP w hw0 A (fun ρ' => ρ' = .cons x ρ) k (fun _ y => R ρ y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.bind c k) R := by
  intro ρ hp y hy
  obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind
    (lowerPrefixOpC_bind_wireEval ℓ MP w hw0 c k ρ ▸ hy)
  exact hk ρ x hp (hc ρ hp x hx) (.cons x ρ) rfl y hyk

theorem prefixKiStepHaltedC_prefixSem_anyA {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {b : QueryBudget} {qStart u u' : ℕ} (hu : u ≤ u')
    (b_on : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl)
    {P : Env Γ → Prop}
    (hPre : ∀ ρ, P ρ →
      PrefixStateSem S ℓ b qStart u (σHE.eval ρ) ∧
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 ∧
      KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w hw0 A P
      (prefixKiStepHaltedC
        (prefixSubprogramsHalted S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
        b_on σHE kqE)
      (fun ρ y =>
        (y.2.1.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1 ∧ y.2.2 = (σHE.eval ρ).2) ∧
        (PrefixStateSem S ℓ b qStart u' y.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1 ∧
          KindGsInv S ℓ y.2) ∧
        PrefixHandleAnsPost ℓ u' y.1) := by
  refine PSuppNF.bind_step
    (a := .prod (PrefixExecSigmaTy S ℓ Pt) (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (Ra := fun ρ vp => vp.1 = σHE.eval ρ) ?_ (fun ρ ⟨vσ, _⟩ hp hvp1 => ?_)
  · intro ρ _ vp hvp
    obtain ⟨vσ, _, hvσ, -, rfl⟩ :=
      gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) (.ret (.pair σHE kqE)) ρ hvp
    exact suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE ρ hqfS hvσ
  · change vσ = σHE.eval ρ at hvp1; subst vσ
    refine PSuppNF.bind_step
      (a := .prod (e2eTargetGameCodec S ℓ Pt).R (drvTy S ℓ Pt))
      (kiStepHaltedClampedC_prefixSem_anyA S ℓ MP w hw0 A hu b_on
        (.fst .v0) (.snd .v0) rfl (by rintro _ rfl; exact hPre ρ hp)) ?_
    rintro _ vStep rfl ⟨hInstEq, hSem', hKi', hGs', hAns'⟩ _ rfl y hyRet
    have hyEq : y = (vStep.1, (vStep.2, (σHE.eval ρ).2)) :=
      suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) _ _ rfl
        (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ _ hyRet)
    rw [hyEq]
    exact ⟨⟨hInstEq, rfl⟩, ⟨hSem', hKi', hGs'⟩, hAns'⟩

theorem prefixKiStepHaltedC_prefixSem {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (_hMPrim : MPrimGuardOn A)
    {b : QueryBudget} {qStart u u' : ℕ} (hu : u ≤ u')
    (b_on : QueryBudget)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl)
    {P : Env Γ → Prop}
    (hPre : ∀ ρ, P ρ →
      PrefixStateSem S ℓ b qStart u (σHE.eval ρ) ∧
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 ∧
      KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (prefixKiStepHaltedC
        (prefixSubprogramsHalted S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
        b_on σHE kqE)
      (fun ρ y =>
        (y.2.1.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1 ∧ y.2.2 = (σHE.eval ρ).2) ∧
        (PrefixStateSem S ℓ b qStart u' y.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1 ∧
          KindGsInv S ℓ y.2) ∧
        PrefixHandleAnsPost ℓ u' y.1) :=
  prefixKiStepHaltedC_prefixSem_anyA S ℓ MP w (hwPos hWin) A hu b_on σHE kqE hqfS hPre

@[simp] theorem guardPurePrefixRed2_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).σ = Rp.σ := rfl

@[simp] theorem haltedPurePrefixRed2Sat_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      PrefixExecSigmaTy S ℓ Pt := rfl

@[simp] theorem haltedPurePrefixRed2Guarded_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      PrefixExecSigmaTy S ℓ Pt := rfl

/-- Full unlifted state invariant (`PrefixKeyAndKiRespInv ∧ E2EDrvShort (unlift s.1)`). -/
@[expose] def PrefixAllSuppInv {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKeyAndKiRespInv nInst s ∧
    E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) s.1)

/-- Single-pass 4-phase `SuppC` preservation of `PrefixAllSuppInv` on `redsHalted.prefixRed`. -/
theorem redsHalted_prefixRed_phases_supp_all {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
    let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
    let R₀ := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    (∀ out, SuppC tbl R₀.init (.cons () .nil) out →
      PrefixAllSuppInv nInst out.2) ∧
    (∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote),
      QBundleShort q →
      PrefixAllSuppInv nInst s →
      ∀ res, SuppC tbl R₀.handlePre (.cons s (.cons q .nil)) res →
        match res with
        | .inl rs => PrefixAllSuppInv nInst rs.2
        | .inr cp => PrefixAllSuppInv nInst cp.2.2) ∧
    (∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (pv : Option ℕ) (flip : Bool),
      PrefixAllSuppInv nInst s →
      ∀ rs, SuppC tbl R₀.resume (.cons s (.cons pv (.cons flip .nil))) rs →
        PrefixAllSuppInv nInst rs.2) ∧
    (∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote),
      QBundleShort q →
      PrefixAllSuppInv nInst s →
      ∀ rs, SuppC tbl R₀.handlePost (.cons s (.cons q .nil)) rs →
        PrefixAllSuppInv nInst rs.2) := by
  set b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  set nInst := min qStart (min b_on.q_total S.N_send_tot)
  refine ⟨fun out hSub => ?_, fun s q hQB hs res hSub => ?_,
    fun s pv flip hs rs hSub => ?_, fun s q hQB hs rs hSub => ?_⟩
  · dsimp only [redsHalted, prefixRedHalted, prefixSubprogramsHalted, SuppC] at hSub
    obtain ⟨_, _, -, ⟨vd, vnil, hvd, hvnil, rfl⟩, rfl⟩ := hSub
    have hvnilEq := suppE_eq_eval_of_qFree _ .nil _ rfl hvnil
    obtain ⟨hK, ⟨hI, hM⟩, hKi, hSh⟩ := emptyDrvStateHaltedE_supp_all MP nInst (.bool false) _ rfl hvd
    exact ⟨⟨⟨hK, hI, hM, by rw [hvnilEq]; exact Nat.zero_le _⟩, hKi⟩, hSh⟩
  · dsimp only [redsHalted, prefixRedHalted, prefixHandlePreHalted] at hSub
    obtain ⟨vq, hqEq, hc1⟩ := hSub
    have hqVal : vq = q := hqEq; subst vq
    rcases q with kqOrCtl | iSq
    · obtain ⟨vkc, hvkcEq, hc2⟩ := hc1
      have hvkcVal : vkc = kqOrCtl := hvkcEq; subst vkc
      rcases kqOrCtl with kq | sid
      · unfold prefixKiStepHaltedC at hc2
        obtain ⟨rKi, ⟨_, ⟨vσ, vkq, hvσ, hvkq, rfl⟩, rStep, hrStep, hrKi⟩, hRet⟩ := hc2
        have hvσEq : vσ = s := hvσ; subst vσ
        have hvkqEq : vkq = kq := hvkq; subst vkq
        have hrKiEq := suppE_eq_eval_of_qFree _ _ _ rfl hrKi
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl hRet
        dsimp only [Expr.v0, Expr.v1, Expr.eval, any_env_get_zero, any_env_get_succ] at hrKiEq hRetEq
        rw [hRetEq, hrKiEq]
        obtain ⟨hIEq, hMEq, hK', hKi', hSh'⟩ := kiStepHaltedClampedC_supp_all MP qStart b_on
          (.fst (.fst .v0)) (.snd .v0) _ rfl (suppC_congr_comp rfl hrStep)
        exact ⟨⟨⟨hK' hs.1.1.1, hIEq.symm ▸ hs.1.1.2.1, hMEq.symm ▸ hs.1.1.2.2.1, hs.1.1.2.2.2⟩,
          (hKi' hs.1.1.1 hs.1.2).1⟩, hSh' rfl hQB hs.1.1.1 hs.1.2 hs.2⟩
      · obtain ⟨vStart, hvStart, vProm, hvProm, vcs, hvcsEq, hc3⟩ := hc2
        obtain ⟨hK1, hC1, hKi1, hSh1⟩ := localStartHaltedClampedC_supp_all MP b_on qStart true
          nInst le_rfl .v2 .v0 _ rfl (suppC_congr_comp rfl hvStart)
        have hS1 : PrefixAllSuppInv nInst vStart.2 :=
          ⟨⟨⟨hK1 hs.1.1.1, hC1 hs.1.1.2⟩, hKi1 hs.1.2⟩, hSh1 hs.1.1.1 hs.1.2 hs.2⟩
        have hvProm' : SuppC _
            (.bind (.ret (.pair (.nat (min k nInst)) (.pair (.fst .v0) (.fst (.snd .v0)))))
              (.ite (.lt (.fst .v0) (.nat nInst))
                (promoteSlotKHaltedC nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
                (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))) _ vProm :=
          suppC_congr_comp rfl hvProm
        obtain ⟨vpProm, hvpProm, vcLt, -, hiteProm⟩ := hvProm'
        have hvpPromEq := suppE_eq_eval_of_qFree _ _ _ rfl hvpProm
        dsimp only [Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ] at hvpPromEq
        subst vpProm
        have hPromAll :
            let d' : (drvTy S ℓ Pt).denote := Sum.elim (fun p => p.2) (fun p => p.2.2) vProm
            PrefixAllSuppInv nInst (d', vStart.2.2) := by
          cases vcLt
          · simp only [Bool.false_eq_true, ↓reduceIte] at hiteProm
            have hEq := suppE_eq_eval_of_qFree _ _ _ rfl hiteProm
            dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hEq
            rw [hEq]; exact hS1
          · simp only [↓reduceIte] at hiteProm
            obtain ⟨hStEq, hDC, hDSh⟩ := promoteSlotKHaltedC_supp_all MP nInst nInst
              (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) _ rfl hiteProm
            obtain ⟨hI', hM'⟩ := hDC ⟨hS1.1.1.2.1, hS1.1.1.2.2.1⟩
            exact ⟨⟨⟨hStEq.symm ▸ hS1.1.1.1, hI', hM', hS1.1.1.2.2.2⟩,
              show PrefixKiRespLenInv _ from hStEq.symm ▸ hS1.1.2⟩, hDSh hS1.2⟩
        have hvcsVal : vcs = vProm := hvcsEq; subst vcs
        rcases vProm with ⟨_, d'⟩ | ⟨_, _, d'⟩ <;> {
          have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl hc3
          dsimp only [Expr.v0, Expr.v2, Expr.eval, any_env_get_zero, any_env_get_succ] at hRetEq
          rw [hRetEq]; exact hPromAll }
    · obtain ⟨vSm, hvSm, hRet⟩ := hc1
      have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl hRet
      dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hRetEq
      rw [hRetEq]
      obtain ⟨hStEq, hC', hSh'⟩ := haltedStepLocalSmGenC_supp_all MP
        (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (fun _ _ => rfl) (fun _ _ _ _ => rfl) (e2eSessionTargetIface ℓ Pt) rfl
        b_on qStart qInst qep nInst .v1 (.fst .v0) (.snd .v0) _ rfl (suppC_congr_comp rfl hvSm)
      exact ⟨⟨⟨hStEq.symm ▸ hs.1.1.1, hC' hs.1.1.2⟩,
        show PrefixKiRespLenInv _ from hStEq.symm ▸ hs.1.2⟩, hSh' hs.2⟩
  · dsimp only [redsHalted, prefixRedHalted, prefixSubprogramsHalted, SuppC] at hSub
    obtain ⟨_, _, -, ⟨vd, vsh, hvd, hvsh, rfl⟩, rfl⟩ := hSub
    have hvshEq : vsh = s.2 := suppE_eq_eval_of_qFree _ (.snd .v0) _ rfl hvsh
    obtain ⟨hEq1, hEq4, hEq5, hEq6⟩ := drvSetBitHaltedE_supp_eq MP (.fst .v0) .v2 _ rfl rfl hvd
    dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hEq1 hEq4 hEq5 hEq6
    have hSh' : E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) vd) := by
      have hD := hs.2; rw [drv_unlift_eq_self] at hD ⊢
      exact ⟨hEq1.symm ▸ hD.1, hEq4.symm ▸ hD.2.1, hEq6.symm ▸ hD.2.2⟩
    exact ⟨⟨⟨hEq6.symm ▸ hs.1.1.1, hEq4.symm ▸ hs.1.1.2.1, hEq5.symm ▸ hs.1.1.2.2.1,
      hvshEq.symm ▸ hs.1.1.2.2.2⟩,
      show PrefixKiRespLenInv _ from hEq6.symm ▸ hs.1.2⟩, hSh'⟩
  · dsimp only [redsHalted, prefixRedHalted, prefixHandlePostHalted] at hSub
    obtain ⟨vq, hqEq, hc1⟩ := hSub
    have hqVal : vq = q := hqEq; subst vq
    rcases q with kqOrCtl | iSq
    · obtain ⟨vkc, hvkcEq, hc2⟩ := hc1
      have hvkcVal : vkc = kqOrCtl := hvkcEq; subst vkc
      rcases kqOrCtl with kq | sid
      · unfold prefixKiStepHaltedC at hc2
        obtain ⟨_, ⟨vσ, vkq, hvσ, hvkq, rfl⟩, rStep, hrStep, hrKi⟩ := hc2
        have hvσEq : vσ = s := hvσ; subst vσ
        have hvkqEq : vkq = kq := hvkq; subst vkq
        have hrKiEq := suppE_eq_eval_of_qFree _ _ _ rfl hrKi
        dsimp only [Expr.v0, Expr.v1, Expr.eval, any_env_get_zero, any_env_get_succ] at hrKiEq
        rw [hrKiEq]
        obtain ⟨hIEq, hMEq, hK', hKi', hSh'⟩ := kiStepHaltedClampedC_supp_all MP qStart b_on
          (.fst (.fst .v0)) (.snd .v0) _ rfl (suppC_congr_comp rfl hrStep)
        exact ⟨⟨⟨hK' hs.1.1.1, hIEq.symm ▸ hs.1.1.2.1, hMEq.symm ▸ hs.1.1.2.2.1, hs.1.1.2.2.2⟩,
          (hKi' hs.1.1.1 hs.1.2).1⟩, hSh' rfl hQB hs.1.1.1 hs.1.2 hs.2⟩
      · obtain ⟨vStart, hvStart, hRet⟩ := hc2
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl hRet
        dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hRetEq
        rw [hRetEq]
        obtain ⟨hK1, hC1, hKi1, hSh1⟩ := localStartHaltedClampedC_supp_all MP b_on qStart false
          nInst le_rfl .v2 .v0 _ rfl (suppC_congr_comp rfl hvStart)
        exact ⟨⟨⟨hK1 hs.1.1.1, hC1 hs.1.1.2⟩, hKi1 hs.1.2⟩, hSh1 hs.1.1.1 hs.1.2 hs.2⟩
    · obtain ⟨vcEq, -, hite⟩ := hc1
      cases vcEq
      · simp only [Bool.false_eq_true, ↓reduceIte] at hite
        obtain ⟨vSm, hvSm, hRet⟩ := hite
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl hRet
        dsimp only [Expr.v0, Expr.eval, any_env_get_zero] at hRetEq
        rw [hRetEq]
        obtain ⟨hStEq, hC', hSh'⟩ := haltedStepLocalSmGenC_supp_all MP
          (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (fun _ _ => rfl) (fun _ _ _ _ => rfl) (e2eSessionTargetIface ℓ Pt) rfl
          b_on qStart qInst qep nInst .v1 (.fst .v0) (.snd .v0) _ rfl (suppC_congr_comp rfl hvSm)
        exact ⟨⟨⟨hStEq.symm ▸ hs.1.1.1, hC' hs.1.1.2⟩,
          show PrefixKiRespLenInv _ from hStEq.symm ▸ hs.1.2⟩, hSh' hs.2⟩
      · simp only [↓reduceIte] at hite
        obtain ⟨vExt, hvExt, hRet⟩ := hite
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl hRet
        dsimp only [Expr.v0, Expr.v2, Expr.eval, any_env_get_zero, any_env_get_succ] at hRetEq
        rw [hRetEq]
        obtain ⟨hStEq, hDC, hDSh⟩ := extSmStepHaltedC_supp_all MP b_on nInst nInst
          (.nat (min k nInst)) (.fst .v1) (.snd .v0) _ rfl (suppC_congr_comp rfl hvExt)
        obtain ⟨hI', hM'⟩ := hDC ⟨hs.1.1.2.1, hs.1.1.2.2.1⟩
        exact ⟨⟨⟨hStEq.symm ▸ hs.1.1.1, hI', hM', hs.1.1.2.2.2⟩,
          show PrefixKiRespLenInv _ from hStEq.symm ▸ hs.1.2⟩, hDSh hs.2⟩

end LoweredSubprogramsAndPhases

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
