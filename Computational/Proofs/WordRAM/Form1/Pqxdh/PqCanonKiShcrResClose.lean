/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim2 -- proof-setup: allow-public-import
public import Computational.Specifications.LibsignalCli.ElfNative -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine -- proof-setup: allow-public-import
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscWalk
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.InlineBytesLt
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRangePq
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost

/-!
# Reachability, `compFitsW`, Serializer, and `exactX` Closure for `KeyInd.shcr` (`PqCanonKiShcrResClose`)

Untrusted proof module (`std3` axioms only). Establishes the concrete reachability invariants,
word-fit (`compFitsW`), native serializer step-bounds (`keyIndRSer` / `pbSer`), and exact extra-time
(`exactX`) bounds for all 6 phases of `canonKiShcrHR2` (`clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ramWireMax wordsFor)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB PTag Sig Ty Var
  bits bundleT drKeyT hdrT pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 keyIndSpec primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame ramWireMin shcrWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp mapExpr
  mapOpExpr tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindBaseInit
  shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH
   shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ emptyRoAvlE keyIndCoreFuels roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6
   shcrKindChDoneC shcrKindFinishC shcrKindStTy shcrLiftLegArmK shcrRoArmK shcrRoListAtomicE wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrInitArmPostKH shcrInitArmPreKH shcrKindHandlePostCH shcrKindHandlePreCH
   shcrKindResumeCH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompOpsBLemmas (compOpsB_bind compOpsB_caseSum
  compOpsB_rename exprOpsB_rename)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqBlobOps (bf_bytes bf_pbytes opBlobB pqQ
  pq_opsBaseBoundedQ)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqOpsLinKeyIndInit (compOpsB_dispatch)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.SitesBudgetV (compOpsB exprOpsB)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.LeafAllWalk (AnsLeaf EnvLeaf OpLeaf SmpLeaf compLeaf
  compQFit_of_leaf exprLeaf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (BoundedVal boundedVal_bytes_of_len
  boundedVal_pbytes_of_len boundedVal_pu32 boundedVal_valFitsW sEnc_bytes_len sEnc_pbytes_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (
  compFitsW_canonAuthPrimReSamp_const gsupp_canonAuthPrimReSamp_subset nativeAnsAG_const_eq
  nativeAnsAG_reSamp_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths
  ansBridgeReSamp canonAuthPrimC canonAuthPrimR2 mapQueryComp mapQueryRed2 tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthPTagArgLen WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW (exprOpsB_mapExpr_dw legacyDWB opDWB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide (pqxdhRAMTimeMin_ge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampFixedVal_of_not_needsClamp clampIn2 clampPhase1 clampPhase3 needsClamp
  renClamp1 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag fits_keyIndAnsCap
  kiShcr_hw0 pqAuthPrim_gsuppFiniteAll queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 RoAvlInv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide keyIndNIO
  pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_bits keyIndRSer_time_le pbSer pbSer_bits pbSer_time_le)

/-! ## 1. Scaled Declared-Width Leaf Invariant `DWScale K` & `opDWB` Coverage for `KeyInd.shcr` -/

/-- Scaled declared-width leaf predicate (`1 ≤ K`): a width-`m` byte-string leaf has at most
`K * m` bytes. Preserved across every `opDWB` operator without step-dependent growth! -/
@[expose] def DWScale (K : ℕ) : (b : AtomicSort) → AtomicSort.den 0 Empty b → Prop
  | .pbytes m, x => x.length ≤ K * (m : ℕ)
  | .bytes m, x => x.length ≤ K * (m : ℕ)
  | _, _ => True

set_option exponentiation.threshold 600 in
/-- **Every `opDWB` operator preserves `LeafAll (DWScale K)` for any `1 ≤ K`!** -/
theorem opLeaf_dwScale {K : ℕ} (hK : 1 ≤ K) (o : AtomicPureOp) (ho : opDWB o = true) :
    OpLeaf (O := pqAtomicOps) (DWScale K) o := by
  intro x hx
  have h1m : ∀ m : ℕ+, (m : ℕ) ≤ K * (m : ℕ) := fun m => by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (m : ℕ) hK
  cases o <;> simp only [opDWB, decide_eq_true_eq, Bool.false_eq_true] at ho <;>
    dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, LeafAll, DWScale] at hx ⊢
  case pbytesLit m _ | bytesLit m _ => exact le_trans ho (h1m m)
  case pbytesCat _ _ | bytesCat _ _ => rw [List.length_append, PNat.add_coe, Nat.mul_add]; exact Nat.add_le_add hx.1 hx.2
  case pbytesCons _ _ | bytesCons _ _ => rw [List.length_cons, PNat.add_coe, PNat.val_ofNat, Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add hx hK
  case pbytesWiden _ _ | bytesWiden _ _ => rw [PNat.add_coe, Nat.mul_add]; exact le_trans hx (Nat.le_add_right _ _)
  case pbytesTakeK _ k | bytesTakeK _ k => exact le_trans (List.length_take_le k x) (h1m k)
  case pbytesTake _ | bytesTake _ => exact le_trans (List.length_take_le' x.1 x.2) hx.2
  case pbytesDrop _ | bytesDrop _ => rw [List.length_drop]; exact le_trans (Nat.sub_le _ _) hx.2
  case pbytesToBytes _ => simpa [CryptoVerification.E2E.ofU8] using hx
  case bytesToPbytes _ => simpa [CryptoVerification.E2E.toU8] using hx
  case u32BeBytes => rw [show (CryptoGames.HMAC.toBEBytes 4 x).length = 4 by simp [CryptoGames.HMAC.toBEBytes]]; exact h1m 4
  case u64LeBytes => rw [show (_root_.ReductionDsl.toLEBytes 8 x).length = 8 by simp [_root_.ReductionDsl.toLEBytes]]; exact h1m 8
  case bv128ToBytes16 => rw [show (_root_.ReductionDsl.toLEBytes 16 x).length = 16 by simp [_root_.ReductionDsl.toLEBytes]]; exact h1m 16
  case bv256ToBytes32 => rw [show (CryptoGames.HMAC.keyToBytes32 x).length = 32 by simp [CryptoGames.HMAC.keyToBytes32]]; exact h1m 32
  case bv512ToBytes64 => rw [CryptoVerification.LibsignalSpqrV1.coinBytes_length]; exact h1m 64
  case bv256ToPbytes32 => rw [show (_root_.SignalPqxdh.word256ToBytes x).length = 32 by simp [_root_.SignalPqxdh.word256ToBytes]]; exact h1m 32
  case bv512ToPbytes64 => rw [show (CryptoVerification.E2E.toU8 (CryptoVerification.LibsignalSpqrV1.coinBytes x)).length = 64 by simp [CryptoVerification.E2E.toU8, CryptoVerification.LibsignalSpqrV1.coinBytes_length]]; exact h1m 64
  case idKeySerialize => rw [show x.serialize.length = 33 by simp [CryptoGames.LibsignalSession.IdentityKey.serialize, CryptoGames.LibsignalSession.PublicKey.serialize]]; exact h1m 33
  case pkSerialize => rw [show x.serialize.length = 33 by simp [CryptoGames.LibsignalSession.PublicKey.serialize]]; exact h1m 33
  case pkDeserialize => rcases Except.toOption (CryptoGames.LibsignalSession.PublicKey.deserialize x) with _ | _ <;> trivial
  case plainToBytes => rw [List.Vector.toList_length]; exact Nat.zero_le _
  case bytesToPlain => split_ifs <;> trivial

/-! ### Polymorphic `compOpsB` Walker for All 6 Phases of `shcrKeyInd1KeyKindAtomicProgH` -/

private theorem compOpsB_caseOpt_gen {S0 : Sig} {O : Ops S0} {ι : Type} {T : OracleSpec ι}
    {I : Iface S0 T} {p : O.Op → Bool} {Γ : List (Ty S0)} {a b : Ty S0}
    {e : Expr O Γ (.opt a)} {n : Comp O I Γ b} {s : Comp O I (a :: Γ) b}
    (he : exprOpsB p e = true) (hn : compOpsB p n = true) (hs : compOpsB p s = true) :
    compOpsB p (.caseOpt e n s) = true := by
  simp [compOpsB, he, hn, hs]

private theorem compOpsB_mapComp_tlPrimKeyInd_gen {p : AtomicPureOp → Bool}
    {lp : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op → Bool}
    (hExpr : ∀ {Γ t} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t),
      exprOpsB p (mapExpr e) = exprOpsB lp e)
    (hSmp : ∀ {Γ} (s : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.smp.Samp)
      (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.pqPrimIface.smp.sDom s)),
      compOpsB p (mapComp tlPrimKeyInd (.sample s e)) = true)
    (hQry : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqPrimIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrimIface.dom g))),
      exprOpsB p e = true → compOpsB p (tlPrimKeyInd.mapQuery (Γ := Γ) g e) = true) :
    ∀ {Γ t} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      compOpsB lp c = true → compOpsB p (mapComp tlPrimKeyInd c) = true := by
  intro Γ t c
  induction c with
  | sample s e => intro _; exact hSmp s e
  | query g e => intro h; exact hQry g (mapExpr e) ((hExpr e).trans h)
  | bind _ _ ih1 ih2 => intro h; simp_all [mapComp, compOpsB]
  | _ => simp_all [mapComp, compOpsB]

private theorem compOpsB_runAt2_gen {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ A B R} {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B}
    {c : Comp pqAtomicOps I [A, B] R}
    (ha : exprOpsB p aE = true) (hb : exprOpsB p bE = true) (hc : compOpsB p c = true) :
    compOpsB p (runAt2 aE bE c) = true := by
  simp [runAt2, compOpsB, exprOpsB_rename, compOpsB_rename, ha, hb, hc]

private theorem compOpsB_runAt3_gen {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ A B C R}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {c : Comp pqAtomicOps I [A, B, C] R}
    (ha : exprOpsB p aE = true) (hb : exprOpsB p bE = true)
    (hcE : exprOpsB p cE = true) (hc : compOpsB p c = true) :
    compOpsB p (runAt3 aE bE cE c) = true := by
  simp [runAt3, compOpsB, exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hc]

private theorem compOpsB_runAt4_gen {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ A B C D R}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {c : Comp pqAtomicOps I [A, B, C, D] R}
    (ha : exprOpsB p aE = true) (hb : exprOpsB p bE = true)
    (hcE : exprOpsB p cE = true) (hd : exprOpsB p dE = true) (hc : compOpsB p c = true) :
    compOpsB p (runAt4 aE bE cE dE c) = true := by
  simp [runAt4, compOpsB, exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hd, hc]

private theorem compOpsB_runAt5_gen {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ A B C D E R}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {eE : Expr pqAtomicOps Γ E}
    {c : Comp pqAtomicOps I [A, B, C, D, E] R}
    (ha : exprOpsB p aE = true) (hb : exprOpsB p bE = true)
    (hcE : exprOpsB p cE = true) (hd : exprOpsB p dE = true)
    (he : exprOpsB p eE = true) (hc : compOpsB p c = true) :
    compOpsB p (runAt5 aE bE cE dE eE c) = true := by
  simp [runAt5, compOpsB, exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hd, he, hc]

private theorem compOpsB_runAt6_gen {p : pqAtomicOps.Op → Bool} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ A B C D E F R}
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ D} {eE : Expr pqAtomicOps Γ E} {fE : Expr pqAtomicOps Γ F}
    {c : Comp pqAtomicOps I [A, B, C, D, E, F] R}
    (ha : exprOpsB p aE = true) (hb : exprOpsB p bE = true)
    (hcE : exprOpsB p cE = true) (hd : exprOpsB p dE = true)
    (he : exprOpsB p eE = true) (hf : exprOpsB p fE = true) (hc : compOpsB p c = true) :
    compOpsB p (runAt6 aE bE cE dE eE fE c) = true := by
  simp [runAt6, compOpsB, exprOpsB_rename, compOpsB_rename, ha, hb, hcE, hd, he, hf, hc]

private theorem shcrKH_opsB_all (S : Setup) (b : QueryBudget)
    {p : AtomicPureOp → Bool} {lp : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op → Bool}
    (hMap : ∀ {Γ t} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
        _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      compOpsB lp c = true → compOpsB p (mapComp tlPrimKeyInd c) = true)
    (hRoList : ∀ {Γ} (sE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy)),
      exprOpsB p sE = true → exprOpsB p (shcrRoListAtomicE sE) = true)
    (hRoQ : ∀ (cap : ℕ) {Γ} {roListE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _}
      {secE : Expr pqAtomicOps Γ _},
      exprOpsB p roListE = true → exprOpsB p tblE = true → exprOpsB p secE = true →
      compOpsB p (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) = true)
    (hFinVal : ∀ N, p (.finVal N) = true)
    (hInit : compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).init = true)
    (hChDone : compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).chDone = true)
    (hFinish : compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).finish = true)
    (hLegs :
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrInitPrin1KeyLeg (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrCorruptLeg (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrActiveGenSpkLeg S (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrGenOpkLeg (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrTestLeg (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrSetRoRespC = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRevDhLeg (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRevSessLeg (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRegKeyLeg = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrRevSpkLeg (keyIndCoreFuels S b).M_on) = true ∧
      compOpsB lp Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.shcrResumePreRoC = true ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrResumePostRoCH S (keyIndCoreFuels S b).M_on) = true ∧
      (∀ opk : Bool, compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrInitiatePreRoCH S (keyIndCoreFuels S b).M_on opk) = true) ∧
      compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrInitiatePostRoCH S (keyIndCoreFuels S b).M_on) = true ∧
      (∀ opk : Bool, compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.tryPauseHC S (keyIndCoreFuels S b).M_on opk
        (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero) = true) ∧
      (∀ opk : Bool, compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrAcceptPreRoCH S (keyIndCoreFuels S b).M_on opk) = true) ∧
      (∀ opk : Bool, compOpsB lp (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrAcceptPostRoCH S (keyIndCoreFuels S b).M_on opk) = true)) :
    compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).init = true ∧
    compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).chDone = true ∧
    compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).finish = true ∧
    compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).resume = true ∧
    compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true ∧
    compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17⟩ := hLegs
  have hPay : ∀ {Γ} (N : ℕ) (x : Expr pqAtomicOps Γ (.base (.fin N))),
      exprOpsB p x = true → exprOpsB p (Expr.op (O := pqAtomicOps) (AtomicPureOp.finVal N) x) = true :=
    fun N x hx => by simp [exprOpsB, hFinVal N, hx]
  have hPair : ∀ {n1 n2 Γ} (e : Expr pqAtomicOps Γ _), exprOpsB p e = true →
      exprOpsB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finPairToNatE n1 n2 e) = true := by
    intro n1 n2 Γ e he; simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finPairToNatE, exprOpsB, hFinVal, he]
  have hTri : ∀ {n1 n2 n3 Γ} (e : Expr pqAtomicOps Γ _), exprOpsB p e = true →
      exprOpsB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finTripleToNatE n1 n2 n3 e) = true := by
    intro n1 n2 n3 Γ e he; simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.finTripleToNatE, exprOpsB, hFinVal, he]
  have hInitPay : ∀ {N_s Γ} (e : Expr pqAtomicOps Γ _), exprOpsB p e = true →
      exprOpsB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.initPayToNatE N_s S e) = true := by
    intro N_s Γ e he; simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.initPayToNatE, exprOpsB, hFinVal, he]
  have hAccPay : ∀ {N_o Γ} (e : Expr pqAtomicOps Γ _), exprOpsB p e = true →
      exprOpsB p (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.accPayToNatE N_o S e) = true := by
    intro N_o Γ e he; simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.accPayToNatE, exprOpsB, hFinVal, he]
  have hSid : ∀ {Γ} (e : Expr pqAtomicOps Γ _), exprOpsB p e = true →
      exprOpsB p (Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr S e) = true := by
    intro Γ e he; simp [Computational.Proofs.SignalPqxdh.AtomicLift.finSidToNatExpr,
      Computational.Proofs.SignalPqxdh.AtomicLift.aop, Expr.v0, exprOpsB, hFinVal, he]
  have hLift : ∀ {A P} {payE : Expr pqAtomicOps [A, _, _] (embedTy P)}
      {leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [_, P] _},
      exprOpsB p payE = true → compOpsB lp leg = true → compOpsB p (shcrLiftLegArmK S payE leg) = true :=
    fun hp hl => compOpsB_bind (compOpsB_runAt2_gen rfl hp (hMap _ hl)) rfl
  have hRoArm : compOpsB p (shcrRoArmK S (keyIndCoreFuels S b).roCap) = true := by
    unfold shcrRoArmK
    exact compOpsB_bind (hRoQ _ (hRoList _ rfl) rfl rfl) (compOpsB_bind (compOpsB_runAt3_gen rfl rfl rfl (hMap _ l6)) rfl)
  have hInitPost : ∀ (N_s : ℕ) (opk : Bool), compOpsB p (shcrInitArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_s opk) = true := by
    intro N_s opk; unfold shcrInitArmPostKH
    exact compOpsB_bind (compOpsB_runAt2_gen rfl (hInitPay _ rfl) (hMap _ (l13 opk)))
      (compOpsB_caseSum rfl rfl (compOpsB_bind (hRoQ _ (hRoList _ rfl) rfl rfl)
        (compOpsB_bind (compOpsB_runAt4_gen rfl rfl rfl rfl (hMap _ l14)) rfl)))
  have hInitPre : ∀ (N_s : ℕ) (opk : Bool), compOpsB p (shcrInitArmPreKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_s opk) = true := by
    intro N_s opk; unfold shcrInitArmPreKH
    exact compOpsB_bind (compOpsB_runAt2_gen rfl (hInitPay _ rfl) (hMap _ (l15 opk)))
      (compOpsB_caseOpt_gen rfl (compOpsB_bind ((compOpsB_rename _ _ wkTop3).trans (hInitPost N_s opk)) rfl) rfl)
  have hAccPost : ∀ (N_o : ℕ) (opk : Bool), compOpsB p (shcrAccArmPostKH S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap N_o opk) = true := by
    intro N_o opk; unfold shcrAccArmPostKH
    exact compOpsB_bind (compOpsB_runAt2_gen rfl (hAccPay _ rfl) (hMap _ (l16 opk)))
      (compOpsB_caseOpt_gen rfl rfl (compOpsB_bind (hRoQ _ (hRoList _ rfl) rfl rfl)
        (compOpsB_bind (compOpsB_runAt5_gen rfl rfl rfl rfl (hAccPay _ rfl) (hMap _ (l17 opk))) rfl)))
  have hRes : compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).resume = true := by
    show compOpsB p (shcr1KeyKindResumeCH S b) = true
    unfold shcr1KeyKindResumeCH shcrKindResumeCH; dsimp only
    exact compOpsB_bind (compOpsB_runAt3_gen rfl rfl rfl (hMap _ l11))
      (compOpsB_bind (hRoQ _ (hRoList _ rfl) rfl rfl)
        (compOpsB_bind (compOpsB_runAt6_gen rfl rfl rfl rfl rfl rfl (hMap _ l12)) rfl))
  have hPost : compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true := by
    show compOpsB p (shcr1KeyKindHandlePostCH S b) = true
    unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH; dsimp only [↓reduceIte]
    exact compOpsB_dispatch S rfl
      (hLift (hPay S.N_id _ rfl) l1)
      (hLift (hPay S.N_id _ rfl) l2)
      (hLift (hPair _ rfl) l3) (hLift (hTri _ rfl) l4)
      (hInitPost _ true) (hInitPost _ false) (hAccPost _ true) (hAccPost _ false)
      (hLift (hSid _ rfl) l5) hRoArm (hLift rfl l7) (hLift (hSid _ rfl) l8)
      (hLift rfl l9) (hLift (hPair _ rfl) l10)
  have hPre : compOpsB p (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := by
    show compOpsB p (shcr1KeyKindHandlePreCH S b) = true
    unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH; dsimp only [↓reduceIte]
    exact compOpsB_dispatch S rfl
      (compOpsB_bind (hLift (hPay S.N_id _ rfl) l1) rfl)
      (compOpsB_bind (hLift (hPay S.N_id _ rfl) l2) rfl)
      (compOpsB_bind (hLift (hPair _ rfl) l3) rfl) (compOpsB_bind (hLift (hTri _ rfl) l4) rfl)
      (hInitPre _ true) (hInitPre _ false)
      (compOpsB_bind (hAccPost _ true) rfl) (compOpsB_bind (hAccPost _ false) rfl)
      (compOpsB_bind (hLift (hSid _ rfl) l5) rfl) (compOpsB_bind hRoArm rfl)
      (compOpsB_bind (hLift rfl l7) rfl) (compOpsB_bind (hLift (hSid _ rfl) l8) rfl)
      (compOpsB_bind (hLift rfl l9) rfl) (compOpsB_bind (hLift (hPair _ rfl) l10) rfl)
  exact ⟨hInit, hChDone, hFinish, hRes, hPost, hPre⟩

private theorem shcrKH_dw_all (S : Setup) (b : QueryBudget) :
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).init = true ∧
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).chDone = true ∧
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).finish = true ∧
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).resume = true ∧
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true ∧
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true :=
  shcrKH_opsB_all S b
    (compOpsB_mapComp_tlPrimKeyInd_gen (fun e => exprOpsB_mapExpr_dw e)
      (fun s _ => by cases s <;> rfl)
      (fun g e he => by cases g <;> first | exact he | simp [tlPrimKeyInd, Computational.Proofs.SignalPqxdh.AtomicLift.mapKeyIndPrimTag, compOpsB, exprOpsB, opDWB]))
    (fun _ hs => by simp only [shcrRoListAtomicE, exprOpsB, exprOpsB_rename, hs, Bool.true_and]; rfl)
    (fun _ {_ _ _ _} h1 h2 h3 => compOpsB_bind (by simp [compOpsB, exprOpsB, opDWB, h1, h2, h3]) (by as_aux_lemma => kernel_rfl))
    (fun _ => rfl)
    (by simp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindInitC, shcr1KeyKindBaseInit]; split <;> as_aux_lemma => kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
    ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl⟩

theorem shcrKH_dw_init (S : Setup) (b : QueryBudget) :
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).init = true := (shcrKH_dw_all S b).1
theorem shcrKH_dw_chDone (S : Setup) (b : QueryBudget) :
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).chDone = true := (shcrKH_dw_all S b).2.1
theorem shcrKH_dw_finish (S : Setup) (b : QueryBudget) :
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).finish = true := (shcrKH_dw_all S b).2.2.1
theorem shcrKH_dw_resume (S : Setup) (b : QueryBudget) :
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).resume = true := (shcrKH_dw_all S b).2.2.2.1
theorem shcrKH_dw_handlePost (S : Setup) (b : QueryBudget) :
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true := (shcrKH_dw_all S b).2.2.2.2.1
theorem shcrKH_dw_handlePre (S : Setup) (b : QueryBudget) :
    compOpsB opDWB (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := (shcrKH_dw_all S b).2.2.2.2.2

/-! ## 2. `pqPrimToAuthC` / `clampIn2` Transport & `DWScale` / `AuthPTagArgLen` Closure -/

/-- Pull-back answer predicate on `pqPrimIface` from `pqAuthPrimIface`. -/
@[expose] def primPullA (A : AnsPred pqAuthPrimIface) : AnsPred pqPrimIface :=
  fun pt x y => A (.inl pt) x y

theorem gsupp_pqPrimToAuthC (A : AnsPred pqAuthPrimIface) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ),
      gsupp pqAuthPrimIface A (wireEval (pqPrimToAuthC c) ρ) =
        gsupp pqPrimIface (primPullA A) (wireEval c ρ) := by
  have hpure : ∀ {α : Type} (v : α),
      gsupp pqAuthPrimIface A (pure v) ⊆ gsupp pqPrimIface (primPullA A) (pure v) ∧
      gsupp pqPrimIface (primPullA A) (pure v) ⊆ gsupp pqAuthPrimIface A (pure v) := fun _ =>
    ⟨fun _ hy => (RoBothAvlReach.mem_gsupp_pure_iff _).mpr (mem_gsupp_pure hy),
     fun _ hy => (RoBothAvlReach.mem_gsupp_pure_iff _).mpr (mem_gsupp_pure hy)⟩
  have hbind : ∀ {α β : Type} {m₁ : OracleComp (unifSpec + wireSpec pqAuthPrimIface) α}
      {m₂ : OracleComp (unifSpec + wireSpec pqPrimIface) α}
      {k₁ : α → OracleComp (unifSpec + wireSpec pqAuthPrimIface) β}
      {k₂ : α → OracleComp (unifSpec + wireSpec pqPrimIface) β},
      (gsupp pqAuthPrimIface A m₁ ⊆ gsupp pqPrimIface (primPullA A) m₂ ∧
       gsupp pqPrimIface (primPullA A) m₂ ⊆ gsupp pqAuthPrimIface A m₁) →
      (∀ x, gsupp pqAuthPrimIface A (k₁ x) ⊆ gsupp pqPrimIface (primPullA A) (k₂ x) ∧
            gsupp pqPrimIface (primPullA A) (k₂ x) ⊆ gsupp pqAuthPrimIface A (k₁ x)) →
      gsupp pqAuthPrimIface A (m₁ >>= k₁) ⊆ gsupp pqPrimIface (primPullA A) (m₂ >>= k₂) ∧
      gsupp pqPrimIface (primPullA A) (m₂ >>= k₂) ⊆ gsupp pqAuthPrimIface A (m₁ >>= k₁) :=
    fun hm hk =>
      ⟨RoBothAvlReach.gsupp_bind_congr_sub A (primPullA A) hm.1 (fun x _ => (hk x).1),
       RoBothAvlReach.gsupp_bind_congr_sub (primPullA A) A hm.2 (fun x _ => (hk x).2)⟩
  intro Γ t c
  have hSub : ∀ (ρ : Env Γ),
      gsupp pqAuthPrimIface A (wireEval (pqPrimToAuthC c) ρ) ⊆
        gsupp pqPrimIface (primPullA A) (wireEval c ρ) ∧
      gsupp pqPrimIface (primPullA A) (wireEval c ρ) ⊆
        gsupp pqAuthPrimIface A (wireEval (pqPrimToAuthC c) ρ) := by
    induction c with
    | ret _ => intro _; exact hpure _
    | sample _ _ =>
      intro ρ; dsimp only [pqPrimToAuthC, wireEval]
      rw [RoBothAvlReach.gsupp_coins_eq A, RoBothAvlReach.gsupp_coins_eq (primPullA A)]
      exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | query pt e =>
      intro ρ
      exact ⟨fun y hy => Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query (primPullA A) pt
          (e.eval ρ) y (gsupp_query_inr_subset A (.inl pt) (e.eval ρ) hy),
        fun y hy => Computational.Proofs.WordRAM.Compile.QueryG.mem_gsupp_query A (.inl pt)
          (e.eval ρ) y (gsupp_query_inr_subset (primPullA A) pt (e.eval ρ) hy)⟩
    | bind _ _ ihc ihk => intro ρ; exact hbind (ihc ρ) (fun x => ihk (.cons x ρ))
    | ite _ _ _ ihc ihd => intro ρ; dsimp only [pqPrimToAuthC, wireEval]; split_ifs <;> [exact ihc ρ; exact ihd ρ]
    | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [pqPrimToAuthC, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
    | caseSum e _ _ ihl ihr => intro ρ; dsimp only [pqPrimToAuthC, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
    | iter m e _ ihb =>
      intro ρ; dsimp only [pqPrimToAuthC, wireEval]; generalize e.eval ρ = a0
      induction m generalizing a0 with
      | zero => exact hpure _
      | succ _ ihm => exact hbind (ihb (.cons a0 ρ)) ihm
    | findM M l _ ihp | anyM M l _ ihp =>
      intro ρ; dsimp only [pqPrimToAuthC, wireEval]; generalize (l.eval ρ).take M = xs
      induction xs with
      | nil => exact hpure _
      | cons x _ ih => exact hbind (ihp (.cons x ρ)) (fun b => by cases b <;> [exact ih; exact hpure _])
    | mapM M l _ ihf =>
      intro ρ; dsimp only [pqPrimToAuthC, wireEval]; generalize (l.eval ρ).take M = xs
      induction xs with
      | nil => exact hpure _
      | cons x _ ih => exact hbind (ihf (.cons x ρ)) (fun _ => hbind ih (fun _ => hpure _))
    | consumeFirstM M l _ _ ihp =>
      intro ρ; dsimp only [pqPrimToAuthC, wireEval]; generalize (l.eval ρ).take M = xs
      induction xs with
      | nil => exact hpure _
      | cons x _ ih =>
        exact hbind (ihp (.cons x ρ)) (fun b => by cases b <;> [exact hbind ih (fun _ => hpure _); exact hpure _])
    | foldM M l z _ ihf =>
      intro ρ; dsimp only [pqPrimToAuthC, wireEval]; generalize (l.eval ρ).take M = xs; generalize z.eval ρ = acc0
      induction xs generalizing acc0 with
      | nil => exact hpure _
      | cons x _ ih => exact hbind (ihf (.cons x (.cons acc0 ρ))) ih
  exact fun ρ => Set.Subset.antisymm (hSub ρ).1 (hSub ρ).2

theorem compQFit_pqPrimToAuthC (A : AnsPred pqAuthPrimIface)
    (Q : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ),
      compQFit (primPullA A) (fun pt x => Q (.inl pt) x) c ρ →
      compQFit A Q (pqPrimToAuthC c) ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, _, hq => hq
  | _, _, .bind c k, ρ, hq =>
    ⟨compQFit_pqPrimToAuthC A Q c ρ hq.1,
      fun x hx => compQFit_pqPrimToAuthC A Q k (.cons x ρ)
        (hq.2 x ((gsupp_pqPrimToAuthC A c ρ).subset hx))⟩
  | _, _, .ite b c d, ρ, hq => by
    dsimp only [pqPrimToAuthC, compQFit] at hq ⊢
    split_ifs at hq ⊢
    · exact compQFit_pqPrimToAuthC A Q c ρ hq
    · exact compQFit_pqPrimToAuthC A Q d ρ hq
  | _, _, .caseOpt e n s, ρ, hq => by
    dsimp only [pqPrimToAuthC, compQFit] at hq ⊢
    cases he : e.eval ρ <;> simp only [he] at hq
    · exact compQFit_pqPrimToAuthC A Q n ρ hq
    · exact compQFit_pqPrimToAuthC A Q s _ hq
  | _, _, .caseSum e l r, ρ, hq => by
    dsimp only [pqPrimToAuthC, compQFit] at hq ⊢
    cases he : e.eval ρ <;> simp only [he] at hq
    · exact compQFit_pqPrimToAuthC A Q l _ hq
    · exact compQFit_pqPrimToAuthC A Q r _ hq
  | _, _, .iter _ e body, ρ, hq => fun j hj a ha =>
    compQFit_pqPrimToAuthC A Q body (.cons a ρ)
      (hq j hj a ((gsupp_pqPrimToAuthC A (.iter j e body) ρ).subset ha))
  | _, _, .findM _ _ p, ρ, hq | _, _, .anyM _ _ p, ρ, hq
  | _, _, .mapM _ _ p, ρ, hq | _, _, .consumeFirstM _ _ p _, ρ, hq =>
    fun x hx => compQFit_pqPrimToAuthC A Q p (.cons x ρ) (hq x hx)
  | _, _, .foldM _ l z f, ρ, hq => fun j hj x hx acc hacc =>
    compQFit_pqPrimToAuthC A Q f (.cons x (.cons acc ρ))
      (hq j hj x hx acc ((gsupp_pqPrimToAuthC A (.foldM j l z f) ρ).subset hacc))

theorem compFitsW_pqPrimToAuthC (w : ℕ) (A : AnsPred pqAuthPrimIface) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ),
      compFitsW w sEnc (primPullA A) c ρ →
      compFitsW w sEnc A (pqPrimToAuthC c) ρ
  | _, _, .ret _, _, hf | _, _, .sample _ _, _, hf | _, _, .query _ _, _, hf => hf
  | _, _, .bind c k, ρ, hf =>
    ⟨compFitsW_pqPrimToAuthC w A c ρ hf.1,
      fun x hx =>
        let ⟨hxF, hk⟩ := hf.2 x ((gsupp_pqPrimToAuthC A c ρ).subset hx)
        ⟨hxF, compFitsW_pqPrimToAuthC w A k (.cons x ρ) hk⟩⟩
  | _, _, .ite _ c d, ρ, hf => by
    refine ⟨hf.1, ?_⟩
    have h2 := hf.2
    split_ifs at h2 ⊢
    · exact compFitsW_pqPrimToAuthC w A c ρ h2
    · exact compFitsW_pqPrimToAuthC w A d ρ h2
  | _, _, .caseOpt e n s, ρ, hf => by
    refine ⟨hf.1, ?_⟩
    have h2 := hf.2
    cases he : e.eval ρ <;> simp only [he] at h2 ⊢
    · exact compFitsW_pqPrimToAuthC w A n ρ h2
    · exact compFitsW_pqPrimToAuthC w A s _ h2
  | _, _, .caseSum e l r, ρ, hf => by
    refine ⟨hf.1, ?_⟩
    have h2 := hf.2
    cases he : e.eval ρ <;> simp only [he] at h2 ⊢
    · exact compFitsW_pqPrimToAuthC w A l _ h2
    · exact compFitsW_pqPrimToAuthC w A r _ h2
  | _, _, .iter _ e body, ρ, hf =>
    ⟨hf.1, hf.2.1, fun j hj a ha =>
      let ⟨haF, hb⟩ := hf.2.2 j hj a ((gsupp_pqPrimToAuthC A (.iter j e body) ρ).subset ha)
      ⟨haF, compFitsW_pqPrimToAuthC w A body (.cons a ρ) hb⟩⟩
  | _, _, .findM _ _ p, ρ, hf | _, _, .anyM _ _ p, ρ, hf | _, _, .mapM _ _ p, ρ, hf =>
    ⟨hf.1, hf.2.1, fun x hx => compFitsW_pqPrimToAuthC w A p (.cons x ρ) (hf.2.2 x hx)⟩
  | _, _, .consumeFirstM _ _ p _, ρ, hf =>
    ⟨hf.1, hf.2.1, fun x hx =>
      ⟨compFitsW_pqPrimToAuthC w A p (.cons x ρ) (hf.2.2 x hx).1, (hf.2.2 x hx).2⟩⟩
  | _, _, .foldM _ l z f, ρ, hf =>
    ⟨hf.1, hf.2.1, hf.2.2.1, fun j hj x hx acc hacc =>
      let ⟨haF, hg⟩ := hf.2.2.2 j hj x hx acc ((gsupp_pqPrimToAuthC A (.foldM j l z f) ρ).subset hacc)
      ⟨haF, compFitsW_pqPrimToAuthC w A f (.cons x (.cons acc ρ)) hg⟩⟩

theorem smpLeaf_dwScale {K : ℕ} : SmpLeaf (DWScale K) pqPrimIface := by
  intro s x _ y _
  cases s with
  | bool | index _ => trivial
  | base b => cases b <;> trivial

/-- Unweighted uniform byte-leaf cap: every `.pbytes _` and `.bytes _` leaf has length `≤ B`. -/
@[expose] def ByteCap (B : ℕ) : (b : AtomicSort) → AtomicSort.den 0 Empty b → Prop
  | .pbytes _, x => x.length ≤ B
  | .bytes _, x => x.length ≤ B
  | _, _ => True

private theorem byteCap_base_of_sEnc {cap : ℕ} (b0 : AtomicSort)
    (v : (Ty.base (S := pqAtomicSig) b0).denote)
    (hlen : (sEnc (S := pqAtomicSig) b0 v).length ≤ cap) :
    ByteCap (cap / 9) b0 v := by
  cases b0 with
  | pbytes m => rw [sEnc_pbytes_len] at hlen; dsimp only [ByteCap]; omega
  | bytes m => rw [sEnc_bytes_len] at hlen; dsimp only [ByteCap]; omega
  | _ => trivial

theorem leafAll_byteCap_of_layNoNat {cap : ℕ} :
    ∀ {t : Ty pqAtomicSig} (L : Computational.Proofs.WordRAM.Native.Layout.Lay t),
      Computational.Proofs.WordRAM.Native.PqAnsBridge.layNoNat L = true →
      ∀ (v : t.denote), (layEnc sEnc L v).length ≤ cap →
        LeafAll (ByteCap (cap / 9)) t v
  | _, .unit, _, _, _ => trivial
  | _, .bool, _, _, _ => trivial
  | _, .base b0 _, _, v, hlen => byteCap_base_of_sEnc b0 v (by simpa [layEnc] using hlen)
  | _, .opt _, _, none, _ => trivial
  | _, .opt L, h, some a, hlen => by
      simp only [layEnc, List.length_cons] at hlen
      exact leafAll_byteCap_of_layNoNat L h a (by omega)
  | _, .prod L M, h, v, hlen => by
      simp only [layEnc, List.length_append] at hlen
      exact ⟨leafAll_byteCap_of_layNoNat L (Bool.and_eq_true_iff.1 h).1 v.1 (by omega),
        leafAll_byteCap_of_layNoNat M (Bool.and_eq_true_iff.1 h).2 v.2 (by omega)⟩
  | _, .sum L _, h, .inl a, hlen => by
      simp only [layEnc, List.length_cons] at hlen
      exact leafAll_byteCap_of_layNoNat L (Bool.and_eq_true_iff.1 h).1 a (by omega)
  | _, .sum _ M, h, .inr b0, hlen => by
      simp only [layEnc, List.length_cons] at hlen
      exact leafAll_byteCap_of_layNoNat M (Bool.and_eq_true_iff.1 h).2 b0 (by omega)
  | _, .nat, h, _, _ | _, .natFix _, h, _, _ | _, .list _, h, _, _ | _, .tag _, h, _, _ =>
      Bool.noConfusion h

theorem ansLeaf_byteCap_prim :
    AnsLeaf (ByteCap 14563) (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) := by
  intro pt x y hy
  have hcap : keyIndAnsCap / 9 = 14563 := by unfold keyIndAnsCap; decide
  rw [← hcap]
  exact leafAll_byteCap_of_layNoNat (pqAuthPrimAnsBridge.codLay (.inl pt))
    (pqAuthPrimAnsBridge.noNat (.inl pt)) y hy

theorem ansLeaf_dwScale {K : ℕ} (hK : 500 ≤ K) :
    AnsLeaf (DWScale K) (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) := by
  intro pt x y hy
  have hbc := ansLeaf_byteCap_prim pt x y hy
  have h32 : ∀ (m : ℕ+), (32 : ℕ) ≤ (m : ℕ) → 14563 ≤ K * (m : ℕ) := fun m hm => by
    have : 500 * 32 ≤ K * (m : ℕ) := Nat.mul_le_mul hK hm
    omega
  cases pt with
  | x25519 | x25519Base | pow8 | sigPkGen =>
    exact le_trans hbc (h32 32 (by decide))
  | isCanonical | sigVerify _ => trivial
  | sigSign _ =>
    exact le_trans hbc (h32 64 (by decide))
  | kemKeyGen =>
    exact ⟨le_trans hbc.1 (h32 1568 (by decide)), le_trans hbc.2 (h32 3168 (by decide))⟩
  | kemEncaps =>
    rcases y with _ | ⟨ss, ct⟩
    · trivial
    · exact ⟨le_trans hbc.1 (h32 32 (by decide)), le_trans hbc.2 (h32 1568 (by decide))⟩
  | kemDecaps =>
    rcases y with _ | ss
    · trivial
    · exact le_trans hbc (h32 32 (by decide))
  | hkdfDerive96 _ =>
    exact ⟨le_trans hbc.1 (h32 32 (by decide)), le_trans hbc.2.1 (h32 32 (by decide)),
      le_trans hbc.2.2 (h32 32 (by decide))⟩

/-! ### `clampPhase1` / `clampPhase3` evaluation & `AuthPTagArgLen` from `DWScale` -/

theorem wireEval_clampPhase1 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {rIn out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [rIn] out) (x : rIn.denote) :
    wireEval (clampPhase1 c) (.cons x .nil) =
      wireEval c (.cons (clampFixedVal rIn x) .nil) := by
  unfold clampPhase1
  by_cases hn : needsClamp rIn = true
  · simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
    exact Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename c renClamp1
      (.cons (clampFixedVal rIn x) .nil)
      (.cons (clampFixedVal rIn x) (.cons x .nil))
      fun {u} v => by
        cases v with
        | zero => rfl
        | succ v' => cases v'
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]

theorem wireEval_clampPhase3 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : rIn2.denote) :
    wireEval (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) =
      wireEval c (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil))) := by
  unfold clampPhase3
  by_cases hn : needsClamp rIn2 = true
  · simp only [hn, ↓reduceIte, wireEval, pure_bind, clampFixedE_eval, Expr.eval, Env.get]
    exact Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename c renClamp3
      (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil)))
      (.cons (clampFixedVal rIn2 y) (.cons v₀ (.cons v₁ (.cons y .nil))))
      fun {u} v => by
        cases v with
        | zero => rfl
        | succ v' =>
          cases v' with
          | zero => rfl
          | succ v'' =>
            cases v'' with
            | zero => rfl
            | succ v''' => cases v'''
  · simp only [Bool.not_eq_true] at hn
    simp only [hn, Bool.false_eq_true, ↓reduceIte, clampFixedVal_of_not_needsClamp hn]

theorem mem_gsupp_clampPhase3 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, rIn2] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : rIn2.denote) {v : out.denote}
    (hv : v ∈ gsupp I A (wireEval (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))))) :
    v ∈ gsupp I A (wireEval c (.cons v₀ (.cons v₁ (.cons (clampFixedVal rIn2 y) .nil)))) := by
  rwa [wireEval_clampPhase3] at hv

/-- Width factor `max tightWidths.sig.val tightWidths.hkdf.val` for `AuthPTagArgLen`. -/
@[expose] def kiTightArgMul : ℕ := max tightWidths.sig.val tightWidths.hkdf.val

theorem authPTagArgLen_of_dwScale {K : ℕ} (pt : PTag)
    (hg : AuthPTagInRange tightWidths (.inl pt))
    {x : (pqPrimIface.dom pt).denote} (hx : LeafAll (DWScale K) (pqPrimIface.dom pt) x) :
    AuthPTagArgLen (K * kiTightArgMul) (.inl pt) x := by
  cases pt with
  | sigSign m =>
    exact le_trans hx.2.1 (Nat.mul_le_mul_left K (le_trans hg (le_max_left _ _)))
  | sigVerify m =>
    exact le_trans hx.2.1 (Nat.mul_le_mul_left K (le_trans hg (le_max_left _ _)))
  | hkdfDerive96 m =>
    exact le_trans hx (Nat.mul_le_mul_left K (le_trans hg (le_max_right _ _)))
  | _ => trivial

private theorem compQFit_conj {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A : AnsPred I)
    {P Q R : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hPQ : ∀ g x, P g x → Q g x → R g x) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A P cm ρ → compQFit A Q cm ρ → compQFit A R cm ρ
  | _, _, .ret _, _, _, _ | _, _, .sample _ _, _, _, _ => trivial
  | _, _, .query g e, ρ, hp, hq => hPQ g (e.eval ρ) hp hq
  | _, _, .bind c k, ρ, hp, hq =>
    ⟨compQFit_conj A hPQ c ρ hp.1 hq.1,
      fun x hx => compQFit_conj A hPQ k (.cons x ρ) (hp.2 x hx) (hq.2 x hx)⟩
  | _, _, .ite _ c d, ρ, hp, hq => by
    dsimp only [compQFit] at hp hq ⊢
    split_ifs at hp hq ⊢
    · exact compQFit_conj A hPQ c ρ hp hq
    · exact compQFit_conj A hPQ d ρ hp hq
  | _, _, .caseOpt e n s, ρ, hp, hq => by
    dsimp only [compQFit] at hp hq ⊢
    cases he : e.eval ρ <;> simp only [he] at hp hq
    · exact compQFit_conj A hPQ n ρ hp hq
    · exact compQFit_conj A hPQ s _ hp hq
  | _, _, .caseSum e l r, ρ, hp, hq => by
    dsimp only [compQFit] at hp hq ⊢
    cases he : e.eval ρ <;> simp only [he] at hp hq
    · exact compQFit_conj A hPQ l _ hp hq
    · exact compQFit_conj A hPQ r _ hp hq
  | _, _, .iter _ _ body, ρ, hp, hq =>
    fun j hj a ha => compQFit_conj A hPQ body (.cons a ρ) (hp j hj a ha) (hq j hj a ha)
  | _, _, .findM _ _ p, ρ, hp, hq | _, _, .anyM _ _ p, ρ, hp, hq
  | _, _, .mapM _ _ p, ρ, hp, hq | _, _, .consumeFirstM _ _ p _, ρ, hp, hq =>
    fun x hx => compQFit_conj A hPQ p (.cons x ρ) (hp x hx) (hq x hx)
  | _, _, .foldM _ _ _ f, ρ, hp, hq =>
    fun j hj x hx acc hacc =>
      compQFit_conj A hPQ f (.cons x (.cons acc ρ)) (hp j hj x hx acc hacc) (hq j hj x hx acc hacc)

private theorem queriesIn_authRange_pull :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c) →
      QueriesIn (fun pt => AuthPTagInRange tightWidths (.inl pt)) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, h => h
  | _, _, .bind c k, h => ⟨queriesIn_authRange_pull c h.1, queriesIn_authRange_pull k h.2⟩
  | _, _, .ite _ c d, h => ⟨queriesIn_authRange_pull c h.1, queriesIn_authRange_pull d h.2⟩
  | _, _, .caseOpt _ n s, h => ⟨queriesIn_authRange_pull n h.1, queriesIn_authRange_pull s h.2⟩
  | _, _, .caseSum _ l r, h => ⟨queriesIn_authRange_pull l h.1, queriesIn_authRange_pull r h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
    queriesIn_authRange_pull b h

private theorem exprOps_of_sitesB {S_sig : Sig} {O : Ops S_sig} {p : O.Op → Bool}
    {Q : O.Op → Prop} (hQ : ∀ o, p o = true → Q o) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (e : Expr O Γ t),
      exprOpsB p e = true → ExprOps Q e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op o a, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨hQ o h1, exprOps_of_sitesB hQ a h2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => exprOps_of_sitesB hQ a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨exprOps_of_sitesB hQ a h1, exprOps_of_sitesB hQ b h2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .tset c a b, h | _, _, .foldrB _ c a b, h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨exprOps_of_sitesB hQ c h1, exprOps_of_sitesB hQ a h2, exprOps_of_sitesB hQ b h3⟩

private theorem compOps_of_sitesB {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {p : O.Op → Bool} {Q : O.Op → Prop} (hQ : ∀ o, p o = true → Q o) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t),
      compOpsB p c = true → CompOps Q c
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_of_sitesB hQ e h
  | _, _, .bind c k, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨compOps_of_sitesB hQ c h1, compOps_of_sitesB hQ k h2⟩
  | _, _, .ite e c d, h | _, _, .caseOpt e c d, h | _, _, .caseSum e c d, h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨exprOps_of_sitesB hQ e h1, compOps_of_sitesB hQ c h2, compOps_of_sitesB hQ d h3⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨exprOps_of_sitesB hQ e h1, compOps_of_sitesB hQ b h2⟩
  | _, _, .consumeFirstM _ l b mk, h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨exprOps_of_sitesB hQ l h1, compOps_of_sitesB hQ b h2, exprOps_of_sitesB hQ mk h3⟩
  | _, _, .foldM _ l z b, h => by
    obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
    exact ⟨exprOps_of_sitesB hQ l h1, exprOps_of_sitesB hQ z h2, compOps_of_sitesB hQ b h3⟩

/-- **`compQFit ... (AuthPTagArgLen (K * kiTightArgMul))` on `pqPrimToAuthC c`** from
`compOpsB opDWB c = true`, `QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c)`, and
`EnvLeaf (DWScale K) ρ` (`500 ≤ K`). -/
theorem compQFit_pqPrimToAuthC_dwScale {K : ℕ} (hK : 500 ≤ K)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (hOps : compOpsB opDWB c = true)
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c))
    (ρ : Env Γ) (hρ : EnvLeaf (DWScale K) ρ) :
    compQFit (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (AuthPTagArgLen (K * kiTightArgMul)) (pqPrimToAuthC c) ρ := by
  have hK1 : 1 ≤ K := by omega
  have h1 := PqCanonKiShcrLeaves.compQFit_of_queriesIn
    (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) c
    (queriesIn_authRange_pull c hR) ρ
  have h2 := compQFit_of_leaf (P := DWScale K)
    (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
    (fun pt x => LeafAll (DWScale K) (pqPrimIface.dom pt) x)
    (fun _ _ hx => hx) smpLeaf_dwScale (ansLeaf_dwScale hK)
    c ρ (compOps_of_sitesB (fun o ho => opLeaf_dwScale hK1 o ho) c hOps) hρ
  exact compQFit_pqPrimToAuthC (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
    (AuthPTagArgLen (K * kiTightArgMul)) c ρ
    (compQFit_conj _ (fun pt _ hg hx => authPTagArgLen_of_dwScale pt hg hx) c ρ h1 h2)

/-- Guarded-support inclusion from `reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))`
back to raw `c` on `pqPrimIface`. -/
theorem gsupp_canonKiPrim_subset {w : ℕ} (hw0 : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c))
    (ρ : Env Γ) :
    gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA cap)
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) ρ) ⊆
      gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA cap)) (wireEval c ρ) := by
  have hfs : ∀ s x, support (pqBaseSampFn w hw0 s x) ⊆ support (pqAuthPrimIface.smp.samp s x) :=
    fun s x => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)).subset
  have hsub := gsupp_canonAuthPrimReSamp_subset (pqBaseSampFn w hw0) hfs tightWidths
    (fun _ => cap) (fun _ => le_rfl) (pqPrimToAuthC c) hR ρ
  simp only [nativeAnsAG_reSamp_eq, nativeAnsAG_const_eq] at hsub
  exact hsub.trans (gsupp_pqPrimToAuthC (pqAuthPrimAnsBridge.nativeAnsA cap) c ρ).subset

theorem shcrKH_clampPhase1_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths)
      (pqPrimToAuthC (clampPhase1 (shcr1KeyKindInitC S b))) := by
  rw [PqCanonClampIn.pqPrimToAuthC_clampPhase1, PqCanonClampIn.queriesIn_clampPhase1]
  exact (shcrKH_toAuth_inRange S b).init

theorem shcrKH_resume_toAuth_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC (shcr1KeyKindResumeCH S b)) := by
  have h := (shcrKH_toAuth_inRange S b).resume
  simp only [pqPrimToAuthR2, shcrKeyInd1KeyKindAtomicProgH] at h
  exact h

theorem shcrKH_finish_toAuth_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths)
      (pqPrimToAuthC (shcrKindFinishC (keyIndCoreFuels S b).M_on)) := by
  have h := (shcrKH_toAuth_inRange S b).finish
  simp only [pqPrimToAuthR2, shcrKeyInd1KeyKindAtomicProgH] at h
  exact h

theorem shcrKH_clampPhase3_resume_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths)
      (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b))) := by
  rw [PqCanonClampIn.pqPrimToAuthC_clampPhase3, PqCanonClampIn.queriesIn_clampPhase3]
  exact shcrKH_resume_toAuth_inRange S b

theorem shcrKH_clampPhase3_finish_inRange (S : Setup) (b : QueryBudget) :
    QueriesIn (AuthPTagInRange tightWidths)
      (pqPrimToAuthC (clampPhase3 (shcrKindFinishC (keyIndCoreFuels S b).M_on))) := by
  rw [PqCanonClampIn.pqPrimToAuthC_clampPhase3, PqCanonClampIn.queriesIn_clampPhase3]
  exact shcrKH_finish_toAuth_inRange S b

structure FitsWHold {ι : Type} {T : OracleSpec ι}
    (I : Iface pqAtomicSig T) (w : ℕ) (A : AnsPred I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ) : Prop where
  ok : compFitsW (I := I) w sEnc A c ρ

private theorem ball_of_bex_heq {β α₁ α₂ : Type} (hα₁ : α₁ = β) (hα₂ : α₂ = β)
    {S₁ : Set β} {S₂ : Set α₂} {P₁ : α₁ → Prop} {P₂ : α₂ → Prop} (hP : HEq P₁ P₂)
    {inst₁ : Membership α₁ (Set β)} (hi₁ : HEq inst₁ (@Set.instMembership β))
    (hsub : ∀ b0 ∈ S₁, ∃ a ∈ S₂, HEq b0 a)
    (hall : ∀ x ∈ S₂, P₂ x) :
    ∀ (v : α₁), @Membership.mem α₁ (Set β) inst₁ S₁ v → P₁ v := by
  subst hα₁
  subst hα₂
  cases eq_of_heq hP
  cases eq_of_heq hi₁
  intro v hv
  obtain ⟨a, ha, hva⟩ := hsub v hv
  cases eq_of_heq hva
  exact hall v ha

theorem shcrKH_clampIn2_toAuth_inRange (S : Setup) (b : QueryBudget) :
    Computational.Proofs.WordRAM.Compile.CompileSim2On.RedQueriesIn2 (AuthPTagInRange tightWidths)
      (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))) := by
  rw [PqCanonClampIn.pqPrimToAuthR2_clampIn2]
  exact PqCanonClampIn.redQueriesIn2_clampIn2 _ _ (shcrKH_toAuth_inRange S b)

private theorem gsupp_canonKiPrimR2_clamp_resume {κ : Type} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {w : ℕ} (hw0 : 0 < w)
    (R₀ : _root_.ReductionDsl.TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthR2 (clampIn2 R₀)).resume)
    (st0 : R₀.σ.denote) (pv : R₀.π.denote) (y : rIn2.denote) :
    gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 R₀)))).resume
          (.cons st0 (.cons pv (.cons y .nil)))) ⊆
      gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (wireEval R₀.resume (.cons st0 (.cons pv (.cons (clampFixedVal rIn2 y) .nil)))) :=
  fun _ hb => mem_gsupp_clampPhase3 R₀.resume st0 pv y
    (gsupp_canonKiPrim_subset hw0 keyIndAnsCap (clampIn2 R₀).resume hR _ hb)

private theorem gsupp_canonKiPrimR2_clamp_finish {κ : Type} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {w : ℕ} (hw0 : 0 < w)
    (R₀ : _root_.ReductionDsl.TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthR2 (clampIn2 R₀)).finish)
    (st0 : R₀.σ.denote) (c : aOut.denote) (y : rIn2.denote) :
    gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 R₀)))).finish
          (.cons st0 (.cons c (.cons y .nil)))) ⊆
      gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (wireEval R₀.finish (.cons st0 (.cons c (.cons (clampFixedVal rIn2 y) .nil)))) :=
  fun _ hb => mem_gsupp_clampPhase3 R₀.finish st0 c y
    (gsupp_canonKiPrim_subset hw0 keyIndAnsCap (clampIn2 R₀).finish hR _ hb)

private theorem gsupp_canonKiShcrHR2_resume_step3 (S : Setup) (b : QueryBudget)
    (st0 : shcrKindStTy.denote)
    (pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote) (y : Bytes × Bytes) :
    ∀ b0 ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (wireEval (shcrKeyInd1KeyKindAtomicProgH S b).resume
          (.cons st0 (.cons pv (.cons (clampFixedVal (.prod (_root_.SignalPqxdh.Costed.PB 32)
            (_root_.SignalPqxdh.Costed.PB 1568)) y) .nil)))),
      ∃ a ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (wireEval (shcr1KeyKindResumeCH S b)
            (.cons st0 (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))),
        HEq b0 a :=
  fun b0 hb0 => ⟨b0, hb0, HEq.rfl⟩

private theorem bex_of_subset_and_bex {β α : Type} {S₁ S₂ : Set β} {S₃ : Set α}
    (h12 : S₁ ⊆ S₂) (h23 : ∀ x ∈ S₂, ∃ a ∈ S₃, HEq x a) :
    ∀ b0 ∈ S₁, ∃ a ∈ S₃, HEq b0 a :=
  fun b0 hb0 => h23 b0 (h12 hb0)

private theorem gsupp_canonKiShcrHR2_resume_step12 (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw0 : 0 < w) (st0 : shcrKindStTy.denote)
    (pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote) (y : Bytes × Bytes) :
    gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons st0 (.cons pv (.cons y .nil)))) ⊆
      gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (wireEval (shcrKeyInd1KeyKindAtomicProgH S b).resume
          (.cons st0 (.cons pv (.cons (clampFixedVal (.prod (_root_.SignalPqxdh.Costed.PB 32)
            (_root_.SignalPqxdh.Costed.PB 1568)) y) .nil)))) :=
  gsupp_canonKiPrimR2_clamp_resume hw0 (shcrKeyInd1KeyKindAtomicProgH S b)
    (shcrKH_clampIn2_toAuth_inRange S b).resume st0 pv y

theorem gsupp_canonKiShcrHR2_resume_bex (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (st0 : shcrKindStTy.denote)
    (pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote)
    (y : Bytes × Bytes) :
    ∀ b0 ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons st0 (.cons pv (.cons y .nil)))),
      ∃ a ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (wireEval (shcr1KeyKindResumeCH S b)
            (.cons st0 (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))),
        HEq b0 a :=
  bex_of_subset_and_bex (gsupp_canonKiShcrHR2_resume_step12 S b hw0 st0 pv y)
    (gsupp_canonKiShcrHR2_resume_step3 S b st0 pv y)

private theorem gsupp_canonKiShcrHR2_finish_step12 (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw0 : 0 < w) (st0 : shcrKindStTy.denote) (c : Bool) (y : Bytes × Bytes) :
    gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).finish (.cons st0 (.cons c (.cons y .nil)))) ⊆
      gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (wireEval (shcrKeyInd1KeyKindAtomicProgH S b).finish
          (.cons st0 (.cons c (.cons (clampFixedVal (.prod (_root_.SignalPqxdh.Costed.PB 32)
            (_root_.SignalPqxdh.Costed.PB 1568)) y) .nil)))) :=
  gsupp_canonKiPrimR2_clamp_finish hw0 (shcrKeyInd1KeyKindAtomicProgH S b)
    (shcrKH_clampIn2_toAuth_inRange S b).finish st0 c y

private theorem gsupp_canonKiShcrHR2_finish_step3 (S : Setup) (b : QueryBudget)
    (st0 : shcrKindStTy.denote) (c : Bool) (y : Bytes × Bytes) :
    ∀ b0 ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
        (wireEval (shcrKeyInd1KeyKindAtomicProgH S b).finish
          (.cons st0 (.cons c (.cons (clampFixedVal (.prod (_root_.SignalPqxdh.Costed.PB 32)
            (_root_.SignalPqxdh.Costed.PB 1568)) y) .nil)))),
      ∃ a ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (wireEval (shcrKindFinishC (keyIndCoreFuels S b).M_on)
            (.cons st0 (.cons c (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))),
        HEq b0 a :=
  fun b0 hb0 => ⟨b0, hb0, HEq.rfl⟩

theorem gsupp_canonKiShcrHR2_finish_bex (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (st0 : shcrKindStTy.denote) (c : Bool) (y : Bytes × Bytes) :
    ∀ b0 ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).finish (.cons st0 (.cons c (.cons y .nil)))),
      ∃ a ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
          (wireEval (shcrKindFinishC (keyIndCoreFuels S b).M_on)
            (.cons st0 (.cons c (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))),
        HEq b0 a :=
  bex_of_subset_and_bex (gsupp_canonKiShcrHR2_finish_step12 S b hw0 st0 c y)
    (gsupp_canonKiShcrHR2_finish_step3 S b st0 c y)

/-! ## 3. Additive List/Nat Invariant `LNLe` & `compFitsW` for All 6 Phases -/

/-- Recursive list-length and `Nat`-value bound `≤ N` on `t : Ty pqAtomicSig`. -/
@[expose] def LNLe (N : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base _, _ => True
  | .unit, _ => True
  | .bool, _ => True
  | .nat, x => x ≤ N
  | .opt _, none => True
  | .opt t, some a => LNLe N t a
  | .prod t u, v => LNLe N t v.1 ∧ LNLe N u v.2
  | .sum t _, .inl a => LNLe N t a
  | .sum _ u, .inr b => LNLe N u b
  | .list t, xs => xs.length ≤ N ∧ ∀ x ∈ xs, LNLe N t x
  | .tbl t, f => ∀ i, LNLe N t (f i)

theorem lnLe_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∀ (t : Ty pqAtomicSig) {v : t.denote}, LNLe N₁ t v → LNLe N₂ t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, _, hv => le_trans hv h
  | .opt _, none, _ => trivial
  | .opt t, some _, hv => lnLe_mono h t hv
  | .prod t u, _, hv => ⟨lnLe_mono h t hv.1, lnLe_mono h u hv.2⟩
  | .sum t _, .inl _, hv => lnLe_mono h t hv
  | .sum _ u, .inr _, hv => lnLe_mono h u hv
  | .list t, _, hv => ⟨le_trans hv.1 h, fun x hx => lnLe_mono h t (hv.2 x hx)⟩
  | .tbl t, _, hv => fun i => lnLe_mono h t (hv i)

@[expose] def EnvLN (N : ℕ) : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => LNLe N t x ∧ EnvLN N ρ

theorem envLN_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∀ {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ}, EnvLN N₁ ρ → EnvLN N₂ ρ
  | _, .nil, _ => trivial
  | _, .cons (t := t) _ _, hρ => ⟨lnLe_mono h t hρ.1, envLN_mono h hρ.2⟩

theorem envLN_get {N : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (ρ : Env Γ) (v : Var Γ t),
      EnvLN N ρ → LNLe N t (ρ.get v)
  | _, _, .cons _ _, .zero, hρ => hρ.1
  | _, _, .cons _ ρ, .succ v, hρ => envLN_get ρ v hρ.2

/-- Type-level check excluding `ghostSt`/`binSt` and bounding `.pbytes m`/`.bytes m` declared
widths by `≤ 6400`. -/
@[expose] def tyByteOK : Ty pqAtomicSig → Bool
  | .base b => decide (Computational.Proofs.WordRAM.Compile.NatRangePq.pbW b ≤ 6400)
  | .unit | .bool | .nat => true
  | .opt t | .list t | .tbl t => tyByteOK t
  | .prod t u | .sum t u => tyByteOK t && tyByteOK u

/-- Maximum `.fin n` modulus appearing in `t`. -/
@[expose] def tyFinMax : Ty pqAtomicSig → ℕ
  | .base (.fin n) => n
  | .base _ | .unit | .bool | .nat => 0
  | .opt t | .list t | .tbl t => tyFinMax t
  | .prod t u | .sum t u => max (tyFinMax t) (tyFinMax u)

/-- Whether `t` contains no `.nat` and no `.list`. -/
@[expose] def noNatListB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool => true
  | .nat | .list _ => false
  | .opt t | .tbl t => noNatListB t
  | .prod t u | .sum t u => noNatListB t && noNatListB u

theorem lnLe_of_noNatListB (N : ℕ) :
    ∀ (t : Ty pqAtomicSig), noNatListB t = true → ∀ (v : t.denote), LNLe N t v
  | .base _, _, _ | .unit, _, _ | .bool, _, _ => trivial
  | .nat, h, _ | .list _, h, _ => Bool.noConfusion h
  | .opt _, _, none => trivial
  | .opt t, h, some a => lnLe_of_noNatListB N t h a
  | .prod t u, h, v =>
    ⟨lnLe_of_noNatListB N t (Bool.and_eq_true_iff.1 h).1 v.1,
     lnLe_of_noNatListB N u (Bool.and_eq_true_iff.1 h).2 v.2⟩
  | .sum t _, h, .inl a => lnLe_of_noNatListB N t (Bool.and_eq_true_iff.1 h).1 a
  | .sum _ u, h, .inr b => lnLe_of_noNatListB N u (Bool.and_eq_true_iff.1 h).2 b
  | .tbl t, h, f => fun i => lnLe_of_noNatListB N t h (f i)

private theorem fits_of_le {w a b : ℕ} (hb : Fits w b) (h : a ≤ b) : Fits w a :=
  fits_mono h hb

/-- Every `DWScale K` leaf on `b` with `pbW b ≤ 6400`, `tyFinMax ≤ N`, `1 ≤ w`, and `Fits w (N + 1)`
has `(sEnc b v).length ≤ 60000 * K + 768 * w + 2048` and `pqAtomicSig.io b v ≤ 202 * K + w + 4`. -/
theorem base_sEnc_and_io_le {w K N : ℕ} (hw1 : 1 ≤ w) (hFitN : Fits w (N + 1)) (b : AtomicSort)
    (hb : Computational.Proofs.WordRAM.Compile.NatRangePq.pbW b ≤ 6400)
    (hfin : tyFinMax (.base b) ≤ N) (v : AtomicSort.den 0 Empty b) (hv : DWScale K b v) :
    (sEnc (S := pqAtomicSig) b v).length ≤ 60000 * K + 768 * w + 2048 ∧
      pqAtomicSig.io b v ≤ 202 * K + w + 4 := by
  have hcap := Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap_sound (S := pqAtomicSig)
    sEnc 768 (Computational.Proofs.WordRAM.Compile.MacroWordAtomic.atomicLeafIO_empty 0).len_le
    _root_.ReductionDsl.pqAtomicSig_ioCapSound
  have hbv : ∀ {k : ℕ} (_ : k ≤ 512) (x : BitVec k), (BitCodec.encode x).length ≤ 60000 * K + 768 * w + 2048 :=
    fun {k} hk x => by have : (BitCodec.encode x).length = k := (by simp); omega
  cases b with
  | pbytes m | bytes m =>
    have hlen : v.length ≤ 6400 * K :=
      le_trans hv (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right K hb)
    refine ⟨?_, by show (v.length + 31) / 32 + 1 ≤ _; omega⟩
    first | (rw [sEnc_pbytes_len]; omega) | (rw [sEnc_bytes_len]; omega)
  | pu32 => exact ⟨by rw [AuthGapDhReach.sEnc_pu32_len]; omega, by show 1 ≤ _; omega⟩
  | u8 | u32 | u64 | bv128 | bv256 => exact ⟨hbv (by decide) v, by show 1 ≤ _; omega⟩
  | bv512 => exact ⟨hbv (by decide) v, by show 2 ≤ _; omega⟩
  | fin n =>
    have hvn := v.isLt; dsimp only [tyFinMax] at hfin; unfold Fits at hFitN
    have hbits : bits v.val ≤ w := bits_le_of_lt_two_pow hw1 (by omega)
    have hdiv1 : bits v.val / 256 ≤ bits v.val := Nat.div_le_self _ _
    have hdiv2 : w / 256 ≤ w := Nat.div_le_self _ _
    have hlen := hcap (.fin n) v w hbits
    dsimp only [Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap,
      _root_.ReductionDsl.AtomicSort.ioCap] at hlen
    exact ⟨le_trans hlen (by omega), by show bits v.val / 256 + 1 ≤ _; omega⟩
  | pk =>
    have hlen := hcap .pk v 2 le_rfl
    dsimp only [Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap,
      _root_.ReductionDsl.AtomicSort.ioCap] at hlen
    exact ⟨le_trans hlen (by omega), by show 2 ≤ _; omega⟩
  | idKey =>
    have hlen := hcap .idKey v 2 le_rfl
    dsimp only [Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap,
      _root_.ReductionDsl.AtomicSort.ioCap] at hlen
    exact ⟨le_trans hlen (by omega), by show 2 ≤ _; omega⟩
  | plain =>
    have hlen := hcap .plain v 1 (by show 0 / 32 + 1 ≤ 1; decide)
    dsimp only [Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap,
      _root_.ReductionDsl.AtomicSort.ioCap] at hlen
    exact ⟨le_trans hlen (by omega), by show 0 / 32 + 1 ≤ _; omega⟩
  | pt => exact Empty.elim v
  | ghostSt | binSt => simp [Computational.Proofs.WordRAM.Compile.NatRangePq.pbW] at hb

theorem valFitsW_of_dwScale_ln {w K N N_top : ℕ} (hw1 : 1 ≤ w) (hTop : N ≤ N_top)
    (hBits : Fits w (60000 * K + 768 * w + 2048)) (hN : Fits w (N_top + 1))
    {t : Ty pqAtomicSig} (htB : tyByteOK t = true) (htF : tyFinMax t ≤ N)
    {v : t.denote} (hDW : LeafAll (DWScale K) t v) (hLN : LNLe N t v) :
    ValFitsW w sEnc t v := by
  have hN1 : Fits w (N + 1) := fits_of_le hN (by omega)
  have hN' : Fits w N := fits_of_le hN (by omega)
  refine boundedVal_valFitsW hBits hN' hN' ?_
  induction t with
  | base b =>
    exact (base_sEnc_and_io_le hw1 hN1 b (of_decide_eq_true htB) htF v hDW).1
  | unit | bool => trivial
  | nat => exact hLN
  | opt u ih =>
    cases v with
    | none => trivial
    | some a => exact ih htB htF hDW hLN
  | prod a b iha ihb =>
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.1 htB
    dsimp only [tyFinMax] at htF
    exact ⟨iha hb1 (le_trans (le_max_left _ _) htF) hDW.1 hLN.1,
      ihb hb2 (le_trans (le_max_right _ _) htF) hDW.2 hLN.2⟩
  | sum a b iha ihb =>
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.1 htB
    dsimp only [tyFinMax] at htF
    cases v with
    | inl x => exact iha hb1 (le_trans (le_max_left _ _) htF) hDW hLN
    | inr y => exact ihb hb2 (le_trans (le_max_right _ _) htF) hDW hLN
  | list u ih =>
    exact ⟨hLN.1, fun x hx => ih htB htF (hDW x hx) (hLN.2 x hx)⟩
  | tbl u ih =>
    exact fun i => ih htB htF (hDW i) (hLN i)

/-- Node count of a list-free, table-free operator signature type. -/
@[expose] def tyNodesFlat : Ty pqAtomicSig → ℕ
  | .base _ | .unit | .bool | .nat => 1
  | .opt t => 1 + tyNodesFlat t
  | .prod t u | .sum t u => 1 + tyNodesFlat t + tyNodesFlat u
  | .list _ | .tbl _ => 0

@[expose] def noListTblB : Ty pqAtomicSig → Bool
  | .base _ | .unit | .bool | .nat => true
  | .opt t => noListTblB t
  | .prod t u | .sum t u => noListTblB t && noListTblB u
  | .list _ | .tbl _ => false

theorem tyIo_le_of_flat {w K N : ℕ} (hw1 : 1 ≤ w) (hFitN : Fits w (N + 1)) :
    ∀ (t : Ty pqAtomicSig), noListTblB t = true → tyByteOK t = true → tyFinMax t ≤ N →
      ∀ (v : t.denote), LeafAll (DWScale K) t v → LNLe N t v →
        t.io v ≤ tyNodesFlat t * (202 * K + w + 4)
  | .base b, _, htB, htF, v, hDW, _ => by
    have h := (base_sEnc_and_io_le hw1 hFitN b (of_decide_eq_true htB) htF v hDW).2
    simpa [Ty.io, tyNodesFlat] using h
  | .unit, _, _, _, _, _, _ => by dsimp only [Ty.io, tyNodesFlat]; omega
  | .bool, _, _, _, _, _, _ => by dsimp only [Ty.io, tyNodesFlat]; omega
  | .nat, _, _, _, (n : ℕ), _, hLN => by
    change n ≤ N at hLN
    have hnlt : n < 2 ^ w := by unfold Fits at hFitN; omega
    have hb : bits n ≤ w := bits_le_of_lt_two_pow hw1 hnlt
    have hd : bits n / 256 ≤ bits n := Nat.div_le_self _ _
    dsimp only [Ty.io, tyNodesFlat]; rw [Nat.one_mul]; omega
  | .opt t, _, _, _, none, _, _ => by
    dsimp only [Ty.io, tyNodesFlat]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .opt t, hLT, htB, htF, some a, hDW, hLN => by
    have ih := tyIo_le_of_flat hw1 hFitN t hLT htB htF a hDW hLN
    dsimp only [Ty.io, tyNodesFlat]; rw [Nat.add_mul, Nat.one_mul]; omega
  | .prod t u, hLT, htB, htF, v, hDW, hLN => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hLT
    obtain ⟨b1, b2⟩ := Bool.and_eq_true_iff.1 htB
    dsimp only [tyFinMax] at htF
    have ih1 := tyIo_le_of_flat hw1 hFitN t h1 b1 (le_trans (le_max_left _ _) htF) v.1 hDW.1 hLN.1
    have ih2 := tyIo_le_of_flat hw1 hFitN u h2 b2 (le_trans (le_max_right _ _) htF) v.2 hDW.2 hLN.2
    dsimp only [Ty.io, tyNodesFlat]
    calc 1 + t.io v.1 + u.io v.2
        ≤ (202 * K + w + 4) + tyNodesFlat t * (202 * K + w + 4) +
            tyNodesFlat u * (202 * K + w + 4) := by omega
      _ = (1 + tyNodesFlat t + tyNodesFlat u) * (202 * K + w + 4) := by ring
  | .sum t u, hLT, htB, htF, .inl x, hDW, hLN => by
    obtain ⟨h1, _⟩ := Bool.and_eq_true_iff.1 hLT
    obtain ⟨b1, _⟩ := Bool.and_eq_true_iff.1 htB
    dsimp only [tyFinMax] at htF
    have ih1 := tyIo_le_of_flat hw1 hFitN t h1 b1 (le_trans (le_max_left _ _) htF) x hDW hLN
    dsimp only [Ty.io, tyNodesFlat]
    calc 1 + t.io x
        ≤ (202 * K + w + 4) + tyNodesFlat t * (202 * K + w + 4) +
            tyNodesFlat u * (202 * K + w + 4) := by omega
      _ = (1 + tyNodesFlat t + tyNodesFlat u) * (202 * K + w + 4) := by ring
  | .sum t u, hLT, htB, htF, .inr y, hDW, hLN => by
    obtain ⟨_, h2⟩ := Bool.and_eq_true_iff.1 hLT
    obtain ⟨_, b2⟩ := Bool.and_eq_true_iff.1 htB
    dsimp only [tyFinMax] at htF
    have ih2 := tyIo_le_of_flat hw1 hFitN u h2 b2 (le_trans (le_max_right _ _) htF) y hDW hLN
    dsimp only [Ty.io, tyNodesFlat]
    calc 1 + u.io y
        ≤ (202 * K + w + 4) + tyNodesFlat t * (202 * K + w + 4) +
            tyNodesFlat u * (202 * K + w + 4) := by omega
      _ = (1 + tyNodesFlat t + tyNodesFlat u) * (202 * K + w + 4) := by ring
  | .list _, hLT, _, _, _, _, _ | .tbl _, hLT, _, _, _, _, _ => Bool.noConfusion hLT

/-- Operator filter for `LNLe` + `compFitsW`: `opDWB o`, flat/bounded dom & cod (`≤ 6400`), and
among `.nat`-returning ops only `.finVal`, `.pbytesLen`, `.bytesLen`, `.pu32ToNat`. -/
@[expose] def opSimpleB (o : AtomicPureOp) : Bool :=
  opDWB o &&
  noListTblB (pqAtomicOps.dom o) && noListTblB (pqAtomicOps.cod o) &&
  tyByteOK (pqAtomicOps.dom o) && tyByteOK (pqAtomicOps.cod o) &&
  decide (tyNodesFlat (pqAtomicOps.dom o) + tyNodesFlat (pqAtomicOps.cod o) ≤ 16) &&
  (noNatListB (pqAtomicOps.cod o) ||
    match o with
    | .finVal _ | .pbytesLen _ | .bytesLen _ | .pu32ToNat => true
    | _ => false)

@[expose] def opConstNeed (o : AtomicPureOp) : ℕ :=
  max
    (match o with
     | .finVal n => n
     | .pu32ToNat => 2 ^ 32
     | _ => 0)
    (max (tyFinMax (pqAtomicOps.dom o)) (tyFinMax (pqAtomicOps.cod o)))

theorem opSimpleB_ln {K N : ℕ} (_hK : 1 ≤ K) (hKN : 6400 * K ≤ N)
    (o : AtomicPureOp) (ho : opSimpleB o = true) (hc : opConstNeed o ≤ N)
    (x : (pqAtomicOps.dom o).denote) (hDW : LeafAll (DWScale K) (pqAtomicOps.dom o) x) :
    LNLe N (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  simp only [opSimpleB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ho
  rcases ho.2 with hno | hnat
  · exact lnLe_of_noNatListB N (pqAtomicOps.cod o) hno _
  · cases o <;> simp at hnat
    case finVal n =>
      dsimp only [opConstNeed] at hc
      show x.val ≤ N
      exact le_trans (Nat.le_of_lt x.isLt) (le_trans (le_max_left _ _) hc)
    case pbytesLen m =>
      have hm : (m : ℕ) ≤ 6400 := of_decide_eq_true ho.1.1.1.2
      show x.length ≤ N
      calc x.length ≤ K * (m : ℕ) := hDW
        _ ≤ K * 6400 := Nat.mul_le_mul_left K hm
        _ = 6400 * K := Nat.mul_comm _ _
        _ ≤ N := hKN
    case bytesLen m =>
      have hm : (m : ℕ) ≤ 6400 := of_decide_eq_true ho.1.1.1.2
      show x.length ≤ N
      calc x.length ≤ K * (m : ℕ) := hDW
        _ ≤ K * 6400 := Nat.mul_le_mul_left K hm
        _ = 6400 * K := Nat.mul_comm _ _
        _ ≤ N := hKN
    case pu32ToNat =>
      dsimp only [opConstNeed] at hc
      show x.toNat ≤ N
      have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
      have h2 : 2 ^ 32 ≤ N := le_trans (le_max_left _ _) hc
      omega

@[expose] def natLit? {Γ : List (Ty pqAtomicSig)} :
    {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Option ℕ
  | _, .nat c => some c
  | _, _ => none

theorem natLit?_eq {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ .nat) (c : ℕ)
    (h : natLit? e = some c) : e = .nat c := by
  unfold natLit? at h; split at h <;> simp_all

@[expose] def exprSimpleB : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .add a b => exprSimpleB a && (natLit? b).isSome
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .tget a b => exprSimpleB a && exprSimpleB b
  | _, _, .mulK _ _ | _, _, .appendL _ _ _ | _, _, .foldrB _ _ _ _ => false
  | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => exprSimpleB a
  | _, _, .ite c a b | _, _, .tset c a b => exprSimpleB c && exprSimpleB a && exprSimpleB b
  | _, _, .caseOpt (t := u) e n s => tyByteOK u && exprSimpleB e && exprSimpleB n && exprSimpleB s
  | _, _, .caseSum (t := u) (u := v) e l r =>
    tyByteOK u && tyByteOK v && exprSimpleB e && exprSimpleB l && exprSimpleB r
  | _, _, .letE (t := u) e b => tyByteOK u && exprSimpleB e && exprSimpleB b
  | _, _, .op o a => opSimpleB o && exprSimpleB a
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => exprSimpleB l && exprSimpleB p

@[expose] def exprMaxC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 0
  | _, _, .nat c => c
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
    max (exprMaxC a) (exprMaxC b)
  | _, _, .appendL M a b => max M (max (exprMaxC a) (exprMaxC b))
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => max k (exprMaxC a)
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => exprMaxC a
  | _, _, .ite c a b | _, _, .tset c a b => max (exprMaxC c) (max (exprMaxC a) (exprMaxC b))
  | _, _, .caseOpt (t := u) e n s =>
    max (tyFinMax u) (max (exprMaxC e) (max (exprMaxC n) (exprMaxC s)))
  | _, _, .caseSum (t := u) (u := v) e l r =>
    max (max (tyFinMax u) (tyFinMax v)) (max (exprMaxC e) (max (exprMaxC l) (exprMaxC r)))
  | _, _, .letE (t := u) e b => max (tyFinMax u) (max (exprMaxC e) (exprMaxC b))
  | _, _, .op o a => max (opConstNeed o) (exprMaxC a)
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
    max (exprMaxC l) (exprMaxC p)
  | _, _, .foldrB _ l z f => max (exprMaxC l) (max (exprMaxC z) (exprMaxC f))

@[expose] def exprLND : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .add a b => exprLND a + (natLit? b).getD 0
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b => max (exprLND a) (exprLND b)
  | _, _, .cons a b => max (exprLND a) (exprLND b + 1)
  | _, _, .appendL M a b => max (exprLND a + M) (exprLND b)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => exprLND a
  | _, _, .ite c a b | _, _, .tset c a b => max (exprLND c) (max (exprLND a) (exprLND b))
  | _, _, .caseOpt e n s => exprLND e + max (exprLND n) (exprLND s)
  | _, _, .caseSum e l r => exprLND e + max (exprLND l) (exprLND r)
  | _, _, .letE e b => exprLND e + exprLND b
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p => exprLND l + exprLND p
  | _, _, .foldrB _ l z f => max (exprLND l) (exprLND z) + exprLND f

theorem exprSimpleB_ops_dw :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprSimpleB e = true → exprOpsB opDWB e = true := by
  intro Γ t e
  induction e with
  | add a b iha _ =>
    intro h; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hb; rw [natLit?_eq b c hc]
    simp [exprOpsB, iha ha]
  | op o a iha =>
    intro h; simp only [exprSimpleB, opSimpleB, Bool.and_eq_true] at h
    simp [exprOpsB, h.1.1.1.1.1.1.1, iha h.2]
  | _ => intro h; simp_all [exprSimpleB, exprOpsB]

theorem exprSimpleB_fitsW_and_ln {w K N_top : ℕ} (hw1 : 1 ≤ w) (hK : 1 ≤ K)
    (hFitN : Fits w (N_top + 1))
    (hFitB : Fits w (60000 * K + 768 * w + 2048))
    (hFitOp : Fits w (opFitsK * w * (16 * (202 * K + w + 4) + 1))) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) (N : ℕ)
      (ρ : Env Γ),
      exprSimpleB e = true →
      Fits w e.cost →
      EnvLeaf (DWScale K) ρ →
      EnvLN N ρ →
      exprMaxC e ≤ N →
      6400 * K ≤ N →
      N + exprLND e ≤ N_top →
      exprFitsW w sEnc e ρ ∧ LNLe (N + exprLND e) t (e.eval ρ) := by
  have hM1_fit : ∀ {M c tot : ℕ}, Fits w tot → M * (c + 1) ≤ tot →
      Fits w M ∧ (1 ≤ M → Fits w c) := fun {M c _} hfc hle =>
    ⟨fits_of_le hfc (by have := Nat.mul_le_mul_left M (show 1 ≤ c + 1 by omega); omega),
     fun hM1 => fits_of_le hfc (by have := Nat.mul_le_mul_right (c + 1) hM1; omega)⟩
  have hLeaf : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      exprSimpleB e = true → EnvLeaf (DWScale K) ρ → LeafAll (DWScale K) t (e.eval ρ) :=
    fun e ρ hs hDW => exprLeaf (P := DWScale K) e ρ
      (exprOps_of_sitesB (fun o ho => opLeaf_dwScale hK o ho) e (exprSimpleB_ops_dw e hs)) hDW
  intro Γ t e
  induction e with
  | var v => intro _ ρ _ _ _ hLN _ _ _; exact ⟨trivial, lnLe_mono (by omega) _ (envLN_get ρ v hLN)⟩
  | unit | bool _ | none => intro _ _ _ _ _ _ _ _ _; exact ⟨trivial, trivial⟩
  | nil => intro _ _ _ _ _ _ _ _ _; exact ⟨trivial, Nat.zero_le _, fun _ hx => nomatch hx⟩
  | nat c =>
    intro N ρ _ _ _ _ hC _ hTop
    dsimp only [exprMaxC, exprLND, exprFitsW] at hC hTop ⊢
    exact ⟨fits_of_le hFitN (by omega), by dsimp only [Expr.eval, LNLe]; omega⟩
  | add a b iha _ =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hb; have hbeq := natLit?_eq b c hc; subst hbeq
    simp only [exprMaxC, exprLND, natLit?, Option.getD] at hC hTop ⊢
    have ⟨hfa, hlna⟩ := iha N ρ ha (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have hcN : c ≤ N := le_trans (le_max_right _ _) hC
    have hsum : a.eval ρ + c ≤ N + (exprLND a + c) := (Nat.add_le_add_right hlna c).trans (by omega)
    exact ⟨⟨hfa, fits_of_le hFitN (by omega), fits_of_le hFitN (hsum.trans (le_trans hTop (Nat.le_succ _)))⟩, hsum⟩
  | sub a b iha ihb =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfa, hlna⟩ := iha N ρ ha (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have ⟨hfb, _⟩ := ihb N ρ hb (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN (by omega)
    exact ⟨⟨hfa, hfb⟩, le_trans (Nat.sub_le _ _) (le_trans hlna (Nat.add_le_add_left (le_max_left _ _) N))⟩
  | mulK _ _ | appendL _ _ _ | foldrB _ _ _ _ => intro _ _ hs; exact Bool.noConfusion hs
  | divK k a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfa, hlna⟩ := iha N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN hTop
    have hk : k ≤ N := le_trans (le_max_left _ _) hC
    exact ⟨⟨fits_of_le hFitN (by omega), hfa⟩, le_trans (Nat.div_le_self _ _) hlna⟩
  | modK k a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfa, hlna⟩ := iha N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN hTop
    have hk : k ≤ N := le_trans (le_max_left _ _) hC
    exact ⟨⟨fits_of_le hFitN (by omega), hfa⟩, le_trans (Nat.mod_le _ _) hlna⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    exact ⟨⟨(iha N ρ ha (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
        (le_trans (le_max_left _ _) hC) hKN (by omega)).1,
      (ihb N ρ hb (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
        (le_trans (le_max_right _ _) hC) hKN (by omega)).1⟩, trivial⟩
  | not a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    exact ⟨(iha N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN hC hKN hTop).1, trivial⟩
  | ite c a b ihc iha ihb =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [exprSimpleB, Bool.and_eq_true] at hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have hfc' := (ihc N ρ hs.1.1 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)).1
    dsimp only [exprFitsW, Expr.eval]; split_ifs
    · have ⟨hf, hln⟩ := iha N ρ hs.1.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
      exact ⟨⟨hfc', hf⟩, lnLe_mono (by omega) _ hln⟩
    · have ⟨hf, hln⟩ := ihb N ρ hs.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
      exact ⟨⟨hfc', hf⟩, lnLe_mono (by omega) _ hln⟩
  | pair a b iha ihb =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfa, hlna⟩ := iha N ρ ha (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have ⟨hfb, hlnb⟩ := ihb N ρ hb (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN (by omega)
    exact ⟨⟨hfa, hfb⟩, lnLe_mono (by omega) _ hlna, lnLe_mono (by omega) _ hlnb⟩
  | fst a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    have ⟨hf, hln⟩ := iha N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN hC hKN hTop
    exact ⟨hf, hln.1⟩
  | snd a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    have ⟨hf, hln⟩ := iha N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN hC hKN hTop
    exact ⟨hf, hln.2⟩
  | inl a iha | inr a iha | some a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    exact iha N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN hC hKN hTop
  | caseOpt e n s ihe ihn ihs =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [exprSimpleB, Bool.and_eq_true] at hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfe, hlne⟩ := ihe N ρ hs.1.1.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have hdwe := hLeaf e ρ hs.1.1.2 hDW
    dsimp only [exprFitsW, Expr.eval]; cases hx : e.eval ρ with
    | none =>
      have ⟨hfn, hlnn⟩ := ihn N ρ hs.1.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))) hKN (by omega)
      exact ⟨⟨hfe, hfn⟩, lnLe_mono (by omega) _ hlnn⟩
    | some v =>
      rw [hx] at hlne hdwe
      have hcs : exprMaxC s ≤ N :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
      have ⟨hfs, hlns⟩ := ihs (N + exprLND e) (.cons v ρ) hs.2
        (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) ⟨hdwe, hDW⟩
        ⟨hlne, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
      exact ⟨⟨hfe, hfs⟩, lnLe_mono (by omega) _ hlns⟩
  | caseSum e l r ihe ihl ihr =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [exprSimpleB, Bool.and_eq_true] at hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfe, hlne⟩ := ihe N ρ hs.1.1.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have hdwe := hLeaf e ρ hs.1.1.2 hDW
    have hcl : exprMaxC l ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
    have hcr : exprMaxC r ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
    dsimp only [exprFitsW, Expr.eval]; cases hx : e.eval ρ with
    | inl v =>
      rw [hx] at hlne hdwe
      have ⟨hfl, hlnl⟩ := ihl (N + exprLND e) (.cons v ρ) hs.1.2
        (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) ⟨hdwe, hDW⟩
        ⟨hlne, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
      exact ⟨⟨hfe, hfl⟩, lnLe_mono (by omega) _ hlnl⟩
    | inr v =>
      rw [hx] at hlne hdwe
      have ⟨hfr, hlnr⟩ := ihr (N + exprLND e) (.cons v ρ) hs.2
        (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) ⟨hdwe, hDW⟩
        ⟨hlne, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
      exact ⟨⟨hfe, hfr⟩, lnLe_mono (by omega) _ hlnr⟩
  | letE e b ihe ihb =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [exprSimpleB, Bool.and_eq_true] at hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfe, hlne⟩ := ihe N ρ hs.1.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have hcb : exprMaxC b ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC)
    have ⟨hfb, hlnb⟩ := ihb (N + exprLND e) (.cons (e.eval ρ) ρ) hs.2
      (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) ⟨hLeaf e ρ hs.1.2 hDW, hDW⟩
      ⟨hlne, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
    exact ⟨⟨hfe, hfb⟩, lnLe_mono (by omega) _ hlnb⟩
  | op o a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have hco : opConstNeed o ≤ N := le_trans (le_max_left _ _) hC
    have ⟨hfa, hlna⟩ := iha N ρ ha (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN hTop
    have hdwa := hLeaf a ρ ha hDW
    have ho' := ho; simp only [opSimpleB, Bool.and_eq_true, decide_eq_true_eq] at ho'
    have hdwo := opLeaf_dwScale hK o ho'.1.1.1.1.1.1 (a.eval ρ) hdwa
    have hlno := opSimpleB_ln (N := N + exprLND a) hK (by omega) o ho (by omega) (a.eval ρ) hdwa
    have hco' := hco; dsimp only [opConstNeed] at hco'
    have hfinDom : tyFinMax (pqAtomicOps.dom o) ≤ N + exprLND a :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hco' (Nat.le_add_right _ _))
    have hfinCod : tyFinMax (pqAtomicOps.cod o) ≤ N + exprLND a :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hco' (Nat.le_add_right _ _))
    have hFitNa : Fits w (N + exprLND a + 1) := fits_of_le hFitN (by omega)
    have hioDom := tyIo_le_of_flat hw1 hFitNa (pqAtomicOps.dom o) ho'.1.1.1.1.1.2 ho'.1.1.1.2
      hfinDom (a.eval ρ) hdwa hlna
    have hioCod := tyIo_le_of_flat hw1 hFitNa (pqAtomicOps.cod o) ho'.1.1.1.1.2 ho'.1.1.2
      hfinCod (pqAtomicOps.eval o (a.eval ρ)) hdwo hlno
    have hioSum : pqAtomicOps.ioW o (a.eval ρ) ≤ 16 * (202 * K + w + 4) := by
      unfold _root_.ReductionDsl.Ops.ioW
      calc _ ≤ (tyNodesFlat (pqAtomicOps.dom o) + tyNodesFlat (pqAtomicOps.cod o)) * (202 * K + w + 4) := by
              rw [Nat.add_mul]; omega
        _ ≤ 16 * (202 * K + w + 4) := Nat.mul_le_mul_right _ ho'.1.2
    exact ⟨⟨hfa, valFitsW_of_dwScale_ln hw1 hTop hFitB hFitN ho'.1.1.2 hfinCod hdwo hlno,
      fits_mono (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hioSum 1)) hFitOp⟩, hlno⟩
  | cons x l ihx ihl =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hx, hl⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfx, hlnx⟩ := ihx N ρ hx (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have ⟨hfl, hlnl⟩ := ihl N ρ hl (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN (by omega)
    have hll : (l.eval ρ).length ≤ N + exprLND l := hlnl.1
    refine ⟨⟨hfx, hfl, fits_of_le hFitN (by omega)⟩, by dsimp only [Expr.eval, List.length_cons]; omega, ?_⟩
    intro y hy; rcases List.mem_cons.1 hy with rfl | hy'
    · exact lnLe_mono (by omega) _ hlnx
    · exact lnLe_mono (by omega) _ (hlnl.2 y hy')
  | len l ihl =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    have ⟨hfl, hlnl⟩ := ihl N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN hC hKN hTop
    exact ⟨hfl, hlnl.1⟩
  | take n l ihn ihl =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hn, hl⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfn, _⟩ := ihn N ρ hn (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have ⟨hfl, hlnl⟩ := ihl N ρ hl (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN (by omega)
    exact ⟨⟨hfn, hfl⟩, le_trans (List.length_take_le' _ _) (le_trans hlnl.1 (by omega)),
      fun y hy => lnLe_mono (by omega) _ (hlnl.2 y (List.mem_of_mem_take hy))⟩
  | findB M l p ihl ihp =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfM, hfP⟩ := hM1_fit (M := M) (c := p.cost) hfc (by dsimp only [Expr.cost]; omega)
    have ⟨hfl, hlnl⟩ := ihl N ρ hl (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have hdwl := hLeaf l ρ hl hDW; have hcp : exprMaxC p ≤ N := le_trans (le_max_right _ _) hC
    refine ⟨⟨hfM, hfl, fun x hx => (ihp (N + exprLND l) (.cons x ρ) hp
        (hfP (by rcases M with _ | _ <;> [simp at hx; omega])) ⟨hdwl x (List.mem_of_mem_take hx), hDW⟩
        ⟨hlnl.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)).1⟩, ?_⟩
    dsimp only [Expr.eval]
    rcases hf : ((l.eval ρ).take M).find? (fun x => p.eval (.cons x ρ)) with _ | x
    · trivial
    · exact lnLe_mono (by omega) _ (hlnl.2 x (List.mem_of_mem_take (List.mem_of_find?_eq_some hf)))
  | anyB M l p ihl ihp =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfM, hfP⟩ := hM1_fit (M := M) (c := p.cost) hfc (by dsimp only [Expr.cost]; omega)
    have ⟨hfl, hlnl⟩ := ihl N ρ hl (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have hdwl := hLeaf l ρ hl hDW; have hcp : exprMaxC p ≤ N := le_trans (le_max_right _ _) hC
    exact ⟨⟨hfM, hfl, fun x hx => (ihp (N + exprLND l) (.cons x ρ) hp
      (hfP (by rcases M with _ | _ <;> [simp at hx; omega])) ⟨hdwl x (List.mem_of_mem_take hx), hDW⟩
      ⟨hlnl.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)).1⟩, trivial⟩
  | mapB M l f ihl ihf =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hl, hf⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfM, hfF⟩ := hM1_fit (M := M) (c := f.cost) hfc (by dsimp only [Expr.cost]; omega)
    have ⟨hfl, hlnl⟩ := ihl N ρ hl (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have hdwl := hLeaf l ρ hl hDW; have hcf : exprMaxC f ≤ N := le_trans (le_max_right _ _) hC
    have hBody : ∀ x ∈ (l.eval ρ).take M,
        exprFitsW w sEnc f (.cons x ρ) ∧ LNLe (N + exprLND l + exprLND f) _ (f.eval (.cons x ρ)) :=
      fun x hx => ihf (N + exprLND l) (.cons x ρ) hf
        (hfF (by rcases M with _ | _ <;> [simp at hx; omega])) ⟨hdwl x (List.mem_of_mem_take hx), hDW⟩
        ⟨hlnl.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
    refine ⟨⟨hfM, hfl, fun x hx => (hBody x hx).1⟩,
      by dsimp only [Expr.eval]; rw [List.length_map]; exact le_trans (List.length_take_le' M _) (le_trans hlnl.1 (by omega)),
      fun y hy => ?_⟩
    dsimp only [Expr.eval] at hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact lnLe_mono (by omega) _ (hBody x hx).2
  | tconst a iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    have ⟨hfa, hlna⟩ := iha N ρ hs (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN hC hKN hTop
    exact ⟨hfa, fun _ => hlna⟩
  | tget m i ihm ihi =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hm, hi⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfm, hlnm⟩ := ihm N ρ hm (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have ⟨hfi, _⟩ := ihi N ρ hi (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) hC) hKN (by omega)
    exact ⟨⟨hfm, hfi⟩, lnLe_mono (by omega) _ (hlnm (i.eval ρ))⟩
  | tset m i a ihm ihi iha =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [exprSimpleB, Bool.and_eq_true] at hs; dsimp only [exprMaxC, exprLND] at hC hTop ⊢
    have ⟨hfm, hlnm⟩ := ihm N ρ hs.1.1 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) hC) hKN (by omega)
    have ⟨hfi, _⟩ := ihi N ρ hs.1.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have ⟨hfa, hlna⟩ := iha N ρ hs.2 (fits_of_le hfc (by dsimp only [Expr.cost]; omega)) hDW hLN
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    refine ⟨⟨hfm, hfi, hfa⟩, fun j => ?_⟩
    dsimp only [Expr.eval]; split_ifs <;> [exact lnLe_mono (by omega) _ hlna; exact lnLe_mono (by omega) _ (hlnm j)]

/-! ### 3b. Monadic `compSimpleB`, `compMaxC`, `compLND`, and `compFitsW` for All 6 `KeyInd.shcr` Phases -/

@[expose] def compSimpleB : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrimIface Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprSimpleB e
  | _, _, .bind (t := u) c k => tyByteOK u && compSimpleB c && compSimpleB k
  | _, _, .ite b c d => exprSimpleB b && compSimpleB c && compSimpleB d
  | _, _, .caseOpt (t := u) e n s => tyByteOK u && exprSimpleB e && compSimpleB n && compSimpleB s
  | _, _, .caseSum (t := u) (u := v) e l r =>
    tyByteOK u && tyByteOK v && exprSimpleB e && compSimpleB l && compSimpleB r
  | _, t, .iter _ e body => tyByteOK t && exprSimpleB e && compSimpleB body
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p => exprSimpleB l && compSimpleB p
  | _, _, .consumeFirstM _ _ _ _ => false
  | _, t, .foldM _ l z f => tyByteOK t && exprSimpleB l && exprSimpleB z && compSimpleB f

@[expose] def smpIndexMax : pqPrimIface.smp.Samp → ℕ
  | .index n => n
  | _ => 0

@[expose] def compMaxC : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrimIface Γ t → ℕ
  | _, _, .ret e | _, _, .query _ e => exprMaxC e
  | _, _, .sample s e => max (smpIndexMax s) (exprMaxC e)
  | _, _, .bind (t := u) c k => max (tyFinMax u) (max (compMaxC c) (compMaxC k))
  | _, _, .ite b c d => max (exprMaxC b) (max (compMaxC c) (compMaxC d))
  | _, _, .caseOpt (t := u) e n s =>
    max (tyFinMax u) (max (exprMaxC e) (max (compMaxC n) (compMaxC s)))
  | _, _, .caseSum (t := u) (u := v) e l r =>
    max (max (tyFinMax u) (tyFinMax v)) (max (exprMaxC e) (max (compMaxC l) (compMaxC r)))
  | _, t, .iter _ e body => max (tyFinMax t) (max (exprMaxC e) (compMaxC body))
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p => max (exprMaxC l) (compMaxC p)
  | _, _, .consumeFirstM _ l p mk => max (exprMaxC l) (max (compMaxC p) (exprMaxC mk))
  | _, t, .foldM _ l z f => max (tyFinMax t) (max (exprMaxC l) (max (exprMaxC z) (compMaxC f)))

@[expose] def compLND : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqPrimIface Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLND e
  | _, _, .bind c k => compLND c + compLND k
  | _, _, .ite b c d => max (exprLND b) (max (compLND c) (compLND d))
  | _, _, .caseOpt e n s => exprLND e + max (compLND n) (compLND s)
  | _, _, .caseSum e l r => exprLND e + max (compLND l) (compLND r)
  | _, _, .iter m e body => exprLND e + m * compLND body
  | _, _, .findM _ l p | _, _, .anyM _ l p | _, _, .mapM _ l p => exprLND l + compLND p
  | _, _, .consumeFirstM _ l p mk => exprLND l + compLND p + exprLND mk
  | _, _, .foldM M l z f => max (exprLND l) (exprLND z) + M * compLND f

private theorem natLit?_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t) :
    natLit? (exprRename ξ e) = natLit? e := by
  cases e <;> rfl

theorem exprSimpleB_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t),
      exprSimpleB (exprRename ξ e) = exprSimpleB e := by
  intro Γ Δ t ξ e; induction e generalizing Δ <;> simp [exprRename, exprSimpleB, natLit?_rename, *]

theorem exprMaxC_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t),
      exprMaxC (exprRename ξ e) = exprMaxC e := by
  intro Γ Δ t ξ e; induction e generalizing Δ <;> simp [exprRename, exprMaxC, *]

theorem exprLND_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (e : Expr pqAtomicOps Γ t),
      exprLND (exprRename ξ e) = exprLND e := by
  intro Γ Δ t ξ e; induction e generalizing Δ <;> simp [exprRename, exprLND, natLit?_rename, *]

theorem compSimpleB_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t),
      compSimpleB (compRename ξ c) = compSimpleB c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp [compRename, compSimpleB, exprSimpleB_rename, *]

theorem compMaxC_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t),
      compMaxC (compRename ξ c) = compMaxC c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp [compRename, compMaxC, exprMaxC_rename, *]

theorem compLND_rename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t),
      compLND (compRename ξ c) = compLND c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp [compRename, compLND, exprLND_rename, *]

theorem compSimpleB_ops_dw :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t),
      compSimpleB c = true → compOpsB opDWB c = true := by
  intro Γ t c
  induction c <;> intro h <;> simp_all [compSimpleB, compOpsB, exprSimpleB_ops_dw]

private theorem ptag_cod_props (pt : PTag) :
    tyByteOK (pqPrimIface.cod pt) = true ∧
      tyFinMax (pqPrimIface.cod pt) = 0 ∧
      noNatListB (pqPrimIface.cod pt) = true := by
  cases pt <;> exact ⟨rfl, rfl, rfl⟩

private theorem sample_valFitsW_and_ln {w K N N_top : ℕ} (hw1 : 1 ≤ w) (hTop : N ≤ N_top)
    (hFitN : Fits w (N_top + 1)) (hFitB : Fits w (60000 * K + 768 * w + 2048))
    (s : pqPrimIface.smp.Samp)
    (hs : smpIndexMax s ≤ N)
    (u : (pqPrimIface.smp.sDom s).denote)
    {y : (pqPrimIface.smp.sTy s).denote} (hy : y ∈ support (pqPrimIface.smp.samp s u)) :
    ValFitsW w sEnc (pqPrimIface.smp.sTy s) y ∧ LNLe N (pqPrimIface.smp.sTy s) y := by
  cases s with
  | bool => exact ⟨trivial, trivial⟩
  | index n =>
    dsimp only [smpIndexMax] at hs
    let vy : ℕ := y
    have hyn : vy ≤ n := by
      change vy ∈ support (_root_.ReductionDsl.sampleIndex n) at hy
      simp only [_root_.ReductionDsl.sampleIndex] at hy
      split_ifs at hy with hn0
      · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨x, -, hxy⟩ := hy
        rw [hxy]; exact Nat.le_of_lt x.isLt
      · simp only [support_pure, Set.mem_singleton_iff] at hy
        have hvy : vy = 0 := hy
        rw [hvy]; exact Nat.zero_le _
    exact ⟨fits_of_le (a := vy) hFitN (by omega), le_trans hyn hs⟩
  | base b =>
    have hbOK : tyByteOK (pqPrimIface.smp.sTy (.base b)) = true := by cases b <;> rfl
    have hbFin : tyFinMax (pqPrimIface.smp.sTy (.base b)) ≤ N := by
      have : tyFinMax (pqPrimIface.smp.sTy (.base b)) = 0 := by cases b <;> rfl
      omega
    have hDW : LeafAll (DWScale K) (pqPrimIface.smp.sTy (.base b)) y := by cases b <;> trivial
    have hLN : LNLe N (pqPrimIface.smp.sTy (.base b)) y := by cases b <;> trivial
    exact ⟨valFitsW_of_dwScale_ln hw1 hTop hFitB hFitN hbOK hbFin hDW hLN, hLN⟩

private theorem gsupp_findML_ln {A : AnsPred pqPrimIface} {N : ℕ} {u : Ty pqAtomicSig}
    (p : u.denote → OracleComp (unifSpec + wireSpec pqPrimIface) Bool) :
    ∀ (xs : List u.denote), (∀ x ∈ xs, LNLe N u x) →
      ∀ v ∈ gsupp pqPrimIface A (_root_.ReductionDsl.findML p xs), LNLe N (.opt u) v
  | [], _, v, hv => by rw [mem_gsupp_pure hv]; trivial
  | x :: xs, hxs, v, hv => by
    obtain ⟨b, _, hvb⟩ := mem_gsupp_bind hv
    cases b with
    | false => exact gsupp_findML_ln p xs (fun y hy => hxs y (List.mem_cons_of_mem x hy)) v hvb
    | true => rw [mem_gsupp_pure hvb]; exact hxs x List.mem_cons_self

private theorem gsupp_mapML_ln {A : AnsPred pqPrimIface} {N : ℕ} {u v : Ty pqAtomicSig}
    (f : u.denote → OracleComp (unifSpec + wireSpec pqPrimIface) v.denote) :
    ∀ (xs : List u.denote),
      (∀ x ∈ xs, ∀ y ∈ gsupp pqPrimIface A (f x), LNLe N v y) →
      ∀ ys ∈ gsupp pqPrimIface A (_root_.ReductionDsl.mapML f xs),
        ys.length = xs.length ∧ ∀ y ∈ ys, LNLe N v y
  | [], _, ys, hys => by
    rw [mem_gsupp_pure hys]; exact ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs, hf, ys, hys => by
    obtain ⟨y0, hy0, hrest⟩ := mem_gsupp_bind hys
    obtain ⟨zs, hzs, hpure⟩ := mem_gsupp_bind hrest
    rw [mem_gsupp_pure hpure]
    have ⟨hlen, hmem⟩ := gsupp_mapML_ln f xs (fun x' hx' => hf x' (List.mem_cons_of_mem x hx')) zs hzs
    refine ⟨by simp [hlen], fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with hzy | hz'
    · rw [hzy]; exact hf x List.mem_cons_self y0 hy0
    · exact hmem z hz'

theorem compSimpleB_fitsW_and_ln {w K N_top : ℕ} (hw1 : 1 ≤ w) (hK500 : 500 ≤ K)
    (hFitN : Fits w (N_top + 1))
    (hFitB : Fits w (60000 * K + 768 * w + 2048))
    (hFitOp : Fits w (opFitsK * w * (16 * (202 * K + w + 4) + 1))) :
    let A₀ := primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ t) (N : ℕ) (ρ : Env Γ),
      compSimpleB c = true →
      Fits w c.cost →
      EnvLeaf (DWScale K) ρ →
      EnvLN N ρ →
      compMaxC c ≤ N →
      6400 * K ≤ N →
      N + compLND c ≤ N_top →
      compFitsW w sEnc A₀ c ρ ∧
        ∀ v ∈ gsupp pqPrimIface A₀ (wireEval c ρ), LNLe (N + compLND c) t v := by
  have hK1 : 1 ≤ K := by omega
  let A₀ := primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
  have hM1_fit : ∀ {M c tot : ℕ}, Fits w tot → M * (c + 1) ≤ tot →
      Fits w M ∧ (1 ≤ M → Fits w c) := fun {M c _} hfc hle =>
    ⟨fits_of_le hfc (by have := Nat.mul_le_mul_left M (show 1 ≤ c + 1 by omega); omega),
     fun hM1 => fits_of_le hfc (by have := Nat.mul_le_mul_right (c + 1) hM1; omega)⟩
  have hELeaf : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (ρ : Env Γ),
      exprSimpleB e = true → EnvLeaf (DWScale K) ρ → LeafAll (DWScale K) t (e.eval ρ) :=
    fun e ρ hs hDW => exprLeaf (P := DWScale K) e ρ
      (exprOps_of_sitesB (fun o ho => opLeaf_dwScale hK1 o ho) e (exprSimpleB_ops_dw e hs)) hDW
  have hCLeaf : ∀ {Γ t} (c : Comp pqAtomicOps pqPrimIface Γ t) (ρ : Env Γ),
      compSimpleB c = true → EnvLeaf (DWScale K) ρ →
      ∀ v ∈ gsupp pqPrimIface A₀ (wireEval c ρ), LeafAll (DWScale K) t v :=
    fun c ρ hs hDW => (compLeaf (P := DWScale K) A₀ smpLeaf_dwScale (ansLeaf_dwScale hK500) c ρ
      (compOps_of_sitesB (fun o ho => opLeaf_dwScale hK1 o ho) c (compSimpleB_ops_dw c hs)) hDW).2
  intro _ Γ t c
  induction c with
  | ret e =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    have ⟨hfe, hlne⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp e N ρ hs
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN hC hKN hTop
    exact ⟨hfe, fun v hv => by rw [mem_gsupp_pure hv]; exact hlne⟩
  | sample s e =>
    intro N ρ hs hfc hDW hLN hC hKN hTop; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfe, _⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp e N ρ hs
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN (le_trans (le_max_right _ _) hC) hKN hTop
    have hsN : smpIndexMax s ≤ N + exprLND e := le_trans (le_max_left _ _) (le_trans hC (Nat.le_add_right _ _))
    exact ⟨⟨hfe, fun y hy => (sample_valFitsW_and_ln hw1 hTop hFitN hFitB s hsN (e.eval ρ) hy).1⟩,
      fun y hy => by dsimp only [wireEval] at hy; rw [RoBothAvlReach.gsupp_coins_eq A₀] at hy
                     exact (sample_valFitsW_and_ln hw1 hTop hFitN hFitB s hsN (e.eval ρ) hy).2⟩
  | query pt e =>
    intro N ρ hs hfc hDW hLN hC hKN hTop; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfe, _⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp e N ρ hs
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN hC hKN hTop
    obtain ⟨hbCod, hfCod, hnoCod⟩ := ptag_cod_props pt
    exact ⟨⟨hfe, fun y hy => valFitsW_of_dwScale_ln hw1 hTop hFitB hFitN hbCod (by omega)
        (ansLeaf_dwScale hK500 pt (e.eval ρ) y hy) (lnLe_of_noNatListB _ _ hnoCod y)⟩,
      fun y _ => lnLe_of_noNatListB _ _ hnoCod y⟩
  | bind c k ihc ihk =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [compSimpleB, Bool.and_eq_true] at hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have hfu : tyFinMax _ ≤ N := le_trans (le_max_left _ _) hC
    have hck : compMaxC k ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC)
    have ⟨hfc1, hlnc⟩ := ihc N ρ hs.1.2 (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have hdwc := hCLeaf c ρ hs.1.2 hDW
    have hKRun : ∀ x ∈ gsupp pqPrimIface A₀ (wireEval c ρ),
        compFitsW w sEnc A₀ k (.cons x ρ) ∧
        ∀ v ∈ gsupp pqPrimIface A₀ (wireEval k (.cons x ρ)), LNLe (N + compLND c + compLND k) _ v :=
      fun x hx => ihk (N + compLND c) (.cons x ρ) hs.2 (fits_of_le hfc (by dsimp only [Comp.cost]; omega))
        ⟨hdwc x hx, hDW⟩ ⟨hlnc x hx, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
    exact ⟨⟨hfc1, fun x hx =>
        ⟨valFitsW_of_dwScale_ln hw1 (by omega) hFitB hFitN hs.1.1 (by omega) (hdwc x hx) (hlnc x hx),
         (hKRun x hx).1⟩⟩,
      fun v hv => by obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; exact lnLe_mono (by omega) _ ((hKRun x hx).2 v hv')⟩
  | ite b c d ihc ihd =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [compSimpleB, Bool.and_eq_true] at hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have hfb := (exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp b N ρ hs.1.1
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN (le_trans (le_max_left _ _) hC) hKN (by omega)).1
    dsimp only [compFitsW, wireEval]; split_ifs
    · have ⟨hf, hln⟩ := ihc N ρ hs.1.2 (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
      exact ⟨⟨hfb, hf⟩, fun v hv => lnLe_mono (by omega) _ (hln v hv)⟩
    · have ⟨hf, hln⟩ := ihd N ρ hs.2 (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
      exact ⟨⟨hfb, hf⟩, fun v hv => lnLe_mono (by omega) _ (hln v hv)⟩
  | caseOpt e n s ihn ihs =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [compSimpleB, Bool.and_eq_true] at hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfe, hlne⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp e N ρ hs.1.1.2
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have hdwe := hELeaf e ρ hs.1.1.2 hDW
    dsimp only [compFitsW, wireEval]; cases hx : e.eval ρ with
    | none =>
      have ⟨hfn, hlnn⟩ := ihn N ρ hs.1.2 (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))) hKN (by omega)
      exact ⟨⟨hfe, hfn⟩, fun v hv => lnLe_mono (by omega) _ (hlnn v hv)⟩
    | some u =>
      rw [hx] at hlne hdwe
      have hcs : compMaxC s ≤ N :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
      have ⟨hfs, hlns⟩ := ihs (N + exprLND e) (.cons u ρ) hs.2
        (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) ⟨hdwe, hDW⟩
        ⟨hlne, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
      exact ⟨⟨hfe, hfs⟩, fun v hv => lnLe_mono (by omega) _ (hlns v hv)⟩
  | caseSum e l r ihl ihr =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [compSimpleB, Bool.and_eq_true] at hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfe, hlne⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp e N ρ hs.1.1.2
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have hdwe := hELeaf e ρ hs.1.1.2 hDW
    have hcl : compMaxC l ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
    have hcr : compMaxC r ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
    dsimp only [compFitsW, wireEval]; cases hx : e.eval ρ with
    | inl u =>
      rw [hx] at hlne hdwe
      have ⟨hfl, hlnl⟩ := ihl (N + exprLND e) (.cons u ρ) hs.1.2
        (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) ⟨hdwe, hDW⟩
        ⟨hlne, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
      exact ⟨⟨hfe, hfl⟩, fun v hv => lnLe_mono (by omega) _ (hlnl v hv)⟩
    | inr u =>
      rw [hx] at hlne hdwe
      have ⟨hfr, hlnr⟩ := ihr (N + exprLND e) (.cons u ρ) hs.2
        (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) ⟨hdwe, hDW⟩
        ⟨hlne, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
      exact ⟨⟨hfe, hfr⟩, fun v hv => lnLe_mono (by omega) _ (hlnr v hv)⟩
  | iter m e body ihb =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [compSimpleB, Bool.and_eq_true] at hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfm, hfB⟩ := hM1_fit (M := m) (c := body.cost) hfc (by dsimp only [Comp.cost]; omega)
    have hft : tyFinMax _ ≤ N := le_trans (le_max_left _ _) hC
    have hcb : compMaxC body ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC)
    have ⟨hfe, hlne⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp e N ρ hs.1.2
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have hdwe := hELeaf e ρ hs.1.2 hDW
    have hIter : ∀ j ≤ m, ∀ (Na : ℕ), N + exprLND e ≤ Na → Na + j * compLND body ≤ N_top →
        ∀ a0, LeafAll (DWScale K) _ a0 → LNLe Na _ a0 →
        ∀ a ∈ gsupp pqPrimIface A₀ (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) j a0),
        LeafAll (DWScale K) _ a ∧ LNLe (Na + j * compLND body) _ a := by
      intro j; induction j with
      | zero => intro _ _ _ _ _ hdw0 hln0 _ ha; rw [mem_gsupp_pure ha, Nat.zero_mul, Nat.add_zero]; exact ⟨hdw0, hln0⟩
      | succ j ihj =>
        intro hjm Na hNa hTopJ a0 hdw0 hln0 a ha
        obtain ⟨a1, ha1, ha2⟩ := mem_gsupp_bind ha
        simp only [Nat.succ_mul] at hTopJ
        have ⟨_, hln1⟩ := ihb Na (.cons a0 ρ) hs.2 (hfB (by omega)) ⟨hdw0, hDW⟩
          ⟨hln0, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)
        have ⟨hdwF, hlnF⟩ := ihj (by omega) (Na + compLND body) (by omega) (by omega)
          a1 (hCLeaf body (.cons a0 ρ) hs.2 ⟨hdw0, hDW⟩ a1 ha1) (hln1 a1 ha1) a ha2
        exact ⟨hdwF, (show (Na + compLND body) + j * compLND body = Na + (j + 1) * compLND body by ring) ▸ hlnF⟩
    refine ⟨⟨hfm, hfe, fun j hj a ha => ?_⟩, fun v hv =>
      lnLe_mono (by omega) _ (hIter m le_rfl (N + exprLND e) le_rfl (by omega) (e.eval ρ) hdwe hlne v hv).2⟩
    have hjm : j * compLND body ≤ m * compLND body := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
    have hjm1 : (j + 1) * compLND body ≤ m * compLND body := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at hjm1
    have ⟨hdwa, hlna⟩ := hIter j (Nat.le_of_lt hj) (N + exprLND e) le_rfl (by omega) (e.eval ρ) hdwe hlne a ha
    exact ⟨valFitsW_of_dwScale_ln hw1 (by omega) hFitB hFitN hs.1.1 (by omega) hdwa hlna,
      (ihb (N + exprLND e + j * compLND body) (.cons a ρ) hs.2 (hfB (by omega))
        ⟨hdwa, hDW⟩ ⟨hlna, envLN_mono (by omega) hLN⟩ (by omega) (by omega) (by omega)).1⟩
  | findM M l p ihp =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfM, hfP⟩ := hM1_fit (M := M) (c := p.cost) hfc (by dsimp only [Comp.cost]; omega)
    have ⟨hfl, hlnl⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp l N ρ hl
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN (le_trans (le_max_left _ _) hC) hKN (by omega)
    have hdwl := hELeaf l ρ hl hDW
    exact ⟨⟨hfM, hfl, fun x hx => (ihp (N + exprLND l) (.cons x ρ) hp
        (hfP (by rcases M with _ | _ <;> [simp at hx; omega])) ⟨hdwl x (List.mem_of_mem_take hx), hDW⟩
        ⟨hlnl.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) hLN⟩
        (le_trans (le_max_right _ _) (le_trans hC (Nat.le_add_right _ _))) (by omega) (by omega)).1⟩,
      fun v hv => lnLe_mono (by omega) _
        (gsupp_findML_ln _ ((l.eval ρ).take M) (fun x hx => hlnl.2 x (List.mem_of_mem_take hx)) v hv)⟩
  | anyM M l p ihp =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfM, hfP⟩ := hM1_fit (M := M) (c := p.cost) hfc (by dsimp only [Comp.cost]; omega)
    have ⟨hfl, hlnl⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp l N ρ hl
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN (le_trans (le_max_left _ _) hC) hKN (by omega)
    have hdwl := hELeaf l ρ hl hDW
    exact ⟨⟨hfM, hfl, fun x hx => (ihp (N + exprLND l) (.cons x ρ) hp
        (hfP (by rcases M with _ | _ <;> [simp at hx; omega])) ⟨hdwl x (List.mem_of_mem_take hx), hDW⟩
        ⟨hlnl.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) hLN⟩
        (le_trans (le_max_right _ _) (le_trans hC (Nat.le_add_right _ _))) (by omega) (by omega)).1⟩,
      fun _ _ => trivial⟩
  | mapM M l f ihf =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    obtain ⟨hl, hf⟩ := Bool.and_eq_true_iff.1 hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfM, hfF⟩ := hM1_fit (M := M) (c := f.cost) hfc (by dsimp only [Comp.cost]; omega)
    have ⟨hfl, hlnl⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp l N ρ hl
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN (le_trans (le_max_left _ _) hC) hKN (by omega)
    have hdwl := hELeaf l ρ hl hDW
    have hBody : ∀ x ∈ (l.eval ρ).take M,
        compFitsW w sEnc A₀ f (.cons x ρ) ∧
        ∀ y ∈ gsupp pqPrimIface A₀ (wireEval f (.cons x ρ)), LNLe (N + exprLND l + compLND f) _ y :=
      fun x hx => ihf (N + exprLND l) (.cons x ρ) hf
        (hfF (by rcases M with _ | _ <;> [simp at hx; omega])) ⟨hdwl x (List.mem_of_mem_take hx), hDW⟩
        ⟨hlnl.2 x (List.mem_of_mem_take hx), envLN_mono (by omega) hLN⟩
        (le_trans (le_max_right _ _) (le_trans hC (Nat.le_add_right _ _))) (by omega) (by omega)
    refine ⟨⟨hfM, hfl, fun x hx => (hBody x hx).1⟩, fun ys hys => ?_⟩
    have ⟨hlen, hmem⟩ := gsupp_mapML_ln (N := N + exprLND l + compLND f)
      (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take M) (fun x hx => (hBody x hx).2) ys hys
    exact ⟨by rw [hlen]; exact le_trans (List.length_take_le' M _) (le_trans hlnl.1 (by omega)),
      fun y hy => by simpa [Nat.add_assoc] using hmem y hy⟩
  | consumeFirstM _ _ _ _ => intro _ _ hs; exact Bool.noConfusion hs
  | foldM M l z f ihf =>
    intro N ρ hs hfc hDW hLN hC hKN hTop
    simp only [compSimpleB, Bool.and_eq_true] at hs; dsimp only [compMaxC, compLND] at hC hTop ⊢
    have ⟨hfM, hfF⟩ := hM1_fit (M := M) (c := f.cost) hfc (by dsimp only [Comp.cost]; omega)
    have hft : tyFinMax _ ≤ N := le_trans (le_max_left _ _) hC
    have hcf : compMaxC f ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))
    have ⟨hfl, hlnl⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp l N ρ hs.1.1.2
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hC)) hKN (by omega)
    have ⟨hfz, hlnz⟩ := exprSimpleB_fitsW_and_ln hw1 hK1 hFitN hFitB hFitOp z N ρ hs.1.2
      (fits_of_le hfc (by dsimp only [Comp.cost]; omega)) hDW hLN
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hC))) hKN (by omega)
    have hdwl := hELeaf l ρ hs.1.1.2 hDW; have hdwz := hELeaf z ρ hs.1.2 hDW
    let N0 := N + max (exprLND l) (exprLND z)
    have hFold : ∀ (xs : List _) (Na : ℕ), xs.length ≤ M → N0 ≤ Na → Na + xs.length * compLND f ≤ N_top →
        (∀ x ∈ xs, x ∈ l.eval ρ) → ∀ acc0, LeafAll (DWScale K) _ acc0 → LNLe Na _ acc0 →
        ∀ acc ∈ gsupp pqPrimIface A₀ (_root_.ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) acc0 xs),
        LeafAll (DWScale K) _ acc ∧ LNLe (Na + xs.length * compLND f) _ acc := by
      intro xs; induction xs with
      | nil => intro _ _ _ _ _ _ hdw0 hln0 _ hacc; rw [mem_gsupp_pure hacc]; simpa using And.intro hdw0 hln0
      | cons x xs ihxs =>
        intro Na hlen hN0 hTops hsub acc0 hdw0 hln0 acc hacc
        obtain ⟨acc1, hacc1, hacc2⟩ := mem_gsupp_bind hacc
        simp only [List.length_cons, Nat.succ_mul] at hlen hTops
        have hxl : x ∈ l.eval ρ := hsub x List.mem_cons_self
        have ⟨_, hln1⟩ := ihf Na (.cons x (.cons acc0 ρ)) hs.2 (hfF (by omega))
          ⟨hdwl x hxl, hdw0, hDW⟩ ⟨lnLe_mono (by dsimp only [N0] at hN0; omega) _ (hlnl.2 x hxl),
          hln0, envLN_mono (by dsimp only [N0] at hN0; omega) hLN⟩
          (by dsimp only [N0] at hN0; omega) (by dsimp only [N0] at hN0; omega) (by omega)
        have ⟨hdwF, hlnF⟩ := ihxs (Na + compLND f) (by omega) (by omega) (by omega)
          (fun y hy => hsub y (List.mem_cons_of_mem x hy)) acc1
          (hCLeaf f (.cons x (.cons acc0 ρ)) hs.2 ⟨hdwl x hxl, hdw0, hDW⟩ acc1 hacc1) (hln1 acc1 hacc1) acc hacc2
        exact ⟨hdwF, (show (Na + compLND f) + xs.length * compLND f = Na + (x :: xs).length * compLND f by
          simp only [List.length_cons]; ring) ▸ hlnF⟩
    refine ⟨⟨hfM, hfl, hfz, fun j hj x hx acc hacc => ?_⟩, fun acc hacc => ?_⟩
    · have hxl : x ∈ l.eval ρ := List.mem_of_getElem? hx
      have htkLen : ((l.eval ρ).take j).length ≤ j := List.length_take_le j _
      have hmul1 : ((l.eval ρ).take j).length * compLND f ≤ M * compLND f :=
        Nat.mul_le_mul_right _ (le_trans htkLen (Nat.le_of_lt hj))
      have hmul2 : (((l.eval ρ).take j).length + 1) * compLND f ≤ M * compLND f := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul2
      have ⟨hdwa, hlna⟩ := hFold ((l.eval ρ).take j) N0 (le_trans htkLen (Nat.le_of_lt hj)) le_rfl
        (by dsimp only [N0]; omega) (fun y hy => List.mem_of_mem_take hy) (z.eval ρ) hdwz
        (lnLe_mono (by dsimp only [N0]; omega) _ hlnz) acc hacc
      exact ⟨valFitsW_of_dwScale_ln hw1 (by omega) hFitB hFitN hs.1.1.1 (by dsimp only [N0]; omega) hdwa hlna,
        (ihf (N0 + ((l.eval ρ).take j).length * compLND f) (.cons x (.cons acc ρ))
          hs.2 (hfF (by omega)) ⟨hdwl x hxl, hdwa, hDW⟩
          ⟨lnLe_mono (by dsimp only [N0]; omega) _ (hlnl.2 x hxl), hlna, envLN_mono (by dsimp only [N0]; omega) hLN⟩
          (by dsimp only [N0]; omega) (by dsimp only [N0]; omega) (by dsimp only [N0]; omega)).1⟩
    · have htkLen : ((l.eval ρ).take M).length ≤ M := List.length_take_le M _
      have hmul : ((l.eval ρ).take M).length * compLND f ≤ M * compLND f := Nat.mul_le_mul_right _ htkLen
      have ⟨_, hlna⟩ := hFold ((l.eval ρ).take M) N0 htkLen le_rfl (by dsimp only [N0]; omega)
        (fun y hy => List.mem_of_mem_take hy) (z.eval ρ) hdwz (lnLe_mono (by dsimp only [N0]; omega) _ hlnz) acc hacc
      exact lnLe_mono (by dsimp only [N0]; omega) _ hlna

/-- Bundled static certificate `(compSimpleB, compMaxC ≤ M, compLND ≤ D)` on `Comp` and `Expr`. -/
@[expose] def ExprSimpleOK (M D : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : Prop :=
  exprSimpleB e = true ∧ exprMaxC e ≤ M ∧ exprLND e ≤ D

@[expose] def CompSimpleOK (M D : ℕ) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) : Prop :=
  compSimpleB c = true ∧ compMaxC c ≤ M ∧ compLND c ≤ D

theorem CompSimpleOK.mono {M₁ M₂ D₁ D₂ : ℕ} (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps pqPrimIface Γ t}
    (h : CompSimpleOK M₁ D₁ c) : CompSimpleOK M₂ D₂ c :=
  ⟨h.1, le_trans h.2.1 hM, le_trans h.2.2 hD⟩

theorem CompSimpleOK.of_decideB {M D : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (h : (compSimpleB c && decide (compMaxC c ≤ M) && decide (compLND c ≤ D)) = true) :
    CompSimpleOK M D c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem ExprSimpleOK.of_decideB {M D : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t)
    (h : (exprSimpleB e && decide (exprMaxC e ≤ M) && decide (exprLND e ≤ D)) = true) :
    ExprSimpleOK M D e := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem exprSimpleOK_rename {M D : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {e : Expr pqAtomicOps Γ t}
    (he : ExprSimpleOK M D e) : ExprSimpleOK M D (exprRename ξ e) := by
  rw [ExprSimpleOK, exprSimpleB_rename, exprMaxC_rename, exprLND_rename]; exact he

theorem compSimpleOK_rename {M D : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {c : Comp pqAtomicOps pqPrimIface Γ t}
    (hc : CompSimpleOK M D c) : CompSimpleOK M D (compRename ξ c) := by
  rw [CompSimpleOK, compSimpleB_rename, compMaxC_rename, compLND_rename]; exact hc

theorem compSimpleOK_bind {M D₁ D₂ : ℕ} {Γ : List (Ty pqAtomicSig)} {u t : Ty pqAtomicSig}
    (huB : tyByteOK u = true) (huF : tyFinMax u ≤ M)
    {c : Comp pqAtomicOps pqPrimIface Γ u} {k : Comp pqAtomicOps pqPrimIface (u :: Γ) t}
    (hc : CompSimpleOK M D₁ c) (hk : CompSimpleOK M D₂ k) :
    CompSimpleOK M (D₁ + D₂) (.bind c k) := by
  refine ⟨by simp [compSimpleB, huB, hc.1, hk.1], ?_, ?_⟩
  · dsimp only [compMaxC]; exact max_le huF (max_le hc.2.1 hk.2.1)
  · dsimp only [compLND]; exact Nat.add_le_add hc.2.2 hk.2.2

theorem compSimpleOK_ret {M D : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} (he : ExprSimpleOK M D e) :
    CompSimpleOK M D (.ret e) := he

theorem compSimpleOK_caseOpt {M D_e D : ℕ} {Γ : List (Ty pqAtomicSig)} {u t : Ty pqAtomicSig}
    (huB : tyByteOK u = true) (huF : tyFinMax u ≤ M)
    {e : Expr pqAtomicOps Γ (.opt u)}
    {n : Comp pqAtomicOps pqPrimIface Γ t} {s : Comp pqAtomicOps pqPrimIface (u :: Γ) t}
    (he : ExprSimpleOK M D_e e) (hn : CompSimpleOK M D n) (hs : CompSimpleOK M D s) :
    CompSimpleOK M (D_e + D) (.caseOpt e n s) := by
  refine ⟨by simp [compSimpleB, huB, he.1, hn.1, hs.1], ?_, ?_⟩
  · dsimp only [compMaxC]; exact max_le huF (max_le he.2.1 (max_le hn.2.1 hs.2.1))
  · dsimp only [compLND]; exact Nat.add_le_add he.2.2 (max_le hn.2.2 hs.2.2)

theorem compSimpleOK_caseSum {M D_e D : ℕ} {Γ : List (Ty pqAtomicSig)} {u v t : Ty pqAtomicSig}
    (huB : tyByteOK u = true) (hvB : tyByteOK v = true)
    (huF : tyFinMax u ≤ M) (hvF : tyFinMax v ≤ M)
    {e : Expr pqAtomicOps Γ (.sum u v)}
    {l : Comp pqAtomicOps pqPrimIface (u :: Γ) t} {r : Comp pqAtomicOps pqPrimIface (v :: Γ) t}
    (he : ExprSimpleOK M D_e e) (hl : CompSimpleOK M D l) (hr : CompSimpleOK M D r) :
    CompSimpleOK M (D_e + D) (.caseSum e l r) := by
  refine ⟨by simp [compSimpleB, huB, hvB, he.1, hl.1, hr.1], ?_, ?_⟩
  · dsimp only [compMaxC]; exact max_le (max_le huF hvF) (max_le he.2.1 (max_le hl.2.1 hr.2.1))
  · dsimp only [compLND]; exact Nat.add_le_add he.2.2 (max_le hl.2.2 hr.2.2)

private theorem compSimpleOK_runAt2 {M Da Db Dc : ℕ} {Γ : List (Ty pqAtomicSig)}
    {A B R : Ty pqAtomicSig} (hA : tyByteOK A = true) (hB : tyByteOK B = true)
    (hAF : tyFinMax A ≤ M) (hBF : tyFinMax B ≤ M)
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B}
    {c : Comp pqAtomicOps pqPrimIface [A, B] R}
    (ha : ExprSimpleOK M Da aE) (hb : ExprSimpleOK M Db bE) (hc : CompSimpleOK M Dc c) :
    CompSimpleOK M (Db + (Da + Dc)) (runAt2 aE bE c) :=
  compSimpleOK_bind hB hBF (compSimpleOK_ret hb)
    (compSimpleOK_bind hA hAF (compSimpleOK_ret (exprSimpleOK_rename _ ha)) (compSimpleOK_rename _ hc))

private theorem compSimpleOK_runAt3 {M D : ℕ} {Γ : List (Ty pqAtomicSig)}
    {A B C R : Ty pqAtomicSig} (hA : tyByteOK A = true) (hB : tyByteOK B = true)
    (hC : tyByteOK C = true) (hAF : tyFinMax A ≤ M) (hBF : tyFinMax B ≤ M) (hCF : tyFinMax C ≤ M)
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {c : Comp pqAtomicOps pqPrimIface [A, B, C] R}
    (ha : ExprSimpleOK M 0 aE) (hb : ExprSimpleOK M 0 bE) (hcE : ExprSimpleOK M 0 cE)
    (hc : CompSimpleOK M D c) : CompSimpleOK M D (runAt3 aE bE cE c) :=
  (compSimpleOK_bind hC hCF (compSimpleOK_ret hcE)
    (compSimpleOK_bind hB hBF (compSimpleOK_ret (exprSimpleOK_rename _ hb))
      (compSimpleOK_bind hA hAF (compSimpleOK_ret (exprSimpleOK_rename _ ha))
        (compSimpleOK_rename _ hc)))).mono le_rfl (by omega)

private theorem compSimpleOK_runAt4 {M D : ℕ} {Γ : List (Ty pqAtomicSig)}
    {A B C E R : Ty pqAtomicSig} (hA : tyByteOK A = true) (hB : tyByteOK B = true)
    (hC : tyByteOK C = true) (hE : tyByteOK E = true)
    (hAF : tyFinMax A ≤ M) (hBF : tyFinMax B ≤ M) (hCF : tyFinMax C ≤ M) (hEF : tyFinMax E ≤ M)
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B}
    {cE : Expr pqAtomicOps Γ C} {dE : Expr pqAtomicOps Γ E}
    {c : Comp pqAtomicOps pqPrimIface [A, B, C, E] R}
    (ha : ExprSimpleOK M 0 aE) (hb : ExprSimpleOK M 0 bE) (hcE : ExprSimpleOK M 0 cE)
    (hd : ExprSimpleOK M 0 dE) (hc : CompSimpleOK M D c) : CompSimpleOK M D (runAt4 aE bE cE dE c) :=
  (compSimpleOK_bind hE hEF (compSimpleOK_ret hd)
    (compSimpleOK_bind hC hCF (compSimpleOK_ret (exprSimpleOK_rename _ hcE))
      (compSimpleOK_bind hB hBF (compSimpleOK_ret (exprSimpleOK_rename _ hb))
        (compSimpleOK_bind hA hAF (compSimpleOK_ret (exprSimpleOK_rename _ ha))
          (compSimpleOK_rename _ hc))))).mono le_rfl (by omega)

private theorem compSimpleOK_runAt5 {M De D : ℕ} {Γ : List (Ty pqAtomicSig)}
    {A B C E F R : Ty pqAtomicSig} (hA : tyByteOK A = true) (hB : tyByteOK B = true)
    (hC : tyByteOK C = true) (hE : tyByteOK E = true) (hF : tyByteOK F = true)
    (hAF : tyFinMax A ≤ M) (hBF : tyFinMax B ≤ M) (hCF : tyFinMax C ≤ M)
    (hEF : tyFinMax E ≤ M) (hFF : tyFinMax F ≤ M)
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B}
    {cE : Expr pqAtomicOps Γ C} {dE : Expr pqAtomicOps Γ E} {eE : Expr pqAtomicOps Γ F}
    {c : Comp pqAtomicOps pqPrimIface [A, B, C, E, F] R}
    (ha : ExprSimpleOK M 0 aE) (hb : ExprSimpleOK M 0 bE) (hcE : ExprSimpleOK M 0 cE)
    (hd : ExprSimpleOK M 0 dE) (he : ExprSimpleOK M De eE) (hc : CompSimpleOK M D c) :
    CompSimpleOK M (De + D) (runAt5 aE bE cE dE eE c) :=
  (compSimpleOK_bind hF hFF (compSimpleOK_ret he)
    (compSimpleOK_bind hE hEF (compSimpleOK_ret (exprSimpleOK_rename _ hd))
      (compSimpleOK_bind hC hCF (compSimpleOK_ret (exprSimpleOK_rename _ hcE))
        (compSimpleOK_bind hB hBF (compSimpleOK_ret (exprSimpleOK_rename _ hb))
          (compSimpleOK_bind hA hAF (compSimpleOK_ret (exprSimpleOK_rename _ ha))
            (compSimpleOK_rename _ hc)))))).mono le_rfl (by omega)

private theorem compSimpleOK_runAt6 {M D : ℕ} {Γ : List (Ty pqAtomicSig)}
    {A B C E F G R : Ty pqAtomicSig} (hA : tyByteOK A = true) (hB : tyByteOK B = true)
    (hC : tyByteOK C = true) (hE : tyByteOK E = true) (hF : tyByteOK F = true)
    (hG : tyByteOK G = true) (hAF : tyFinMax A ≤ M) (hBF : tyFinMax B ≤ M)
    (hCF : tyFinMax C ≤ M) (hEF : tyFinMax E ≤ M) (hFF : tyFinMax F ≤ M) (hGF : tyFinMax G ≤ M)
    {aE : Expr pqAtomicOps Γ A} {bE : Expr pqAtomicOps Γ B} {cE : Expr pqAtomicOps Γ C}
    {dE : Expr pqAtomicOps Γ E} {eE : Expr pqAtomicOps Γ F} {fE : Expr pqAtomicOps Γ G}
    {c : Comp pqAtomicOps pqPrimIface [A, B, C, E, F, G] R}
    (ha : ExprSimpleOK M 0 aE) (hb : ExprSimpleOK M 0 bE) (hcE : ExprSimpleOK M 0 cE)
    (hd : ExprSimpleOK M 0 dE) (he : ExprSimpleOK M 0 eE) (hf : ExprSimpleOK M 0 fE)
    (hc : CompSimpleOK M D c) : CompSimpleOK M D (runAt6 aE bE cE dE eE fE c) :=
  (compSimpleOK_bind hG hGF (compSimpleOK_ret hf)
    (compSimpleOK_bind hF hFF (compSimpleOK_ret (exprSimpleOK_rename _ he))
      (compSimpleOK_bind hE hEF (compSimpleOK_ret (exprSimpleOK_rename _ hd))
        (compSimpleOK_bind hC hCF (compSimpleOK_ret (exprSimpleOK_rename _ hcE))
          (compSimpleOK_bind hB hBF (compSimpleOK_ret (exprSimpleOK_rename _ hb))
            (compSimpleOK_bind hA hAF (compSimpleOK_ret (exprSimpleOK_rename _ ha))
              (compSimpleOK_rename _ hc))))))).mono le_rfl (by omega)

private theorem exprSimpleOK_shcrRoListAtomicE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy))
    (hs : ExprSimpleOK (2 ^ 32) 0 sE) : ExprSimpleOK (2 ^ 32) 0 (shcrRoListAtomicE sE) := by
  refine ⟨by simp [shcrRoListAtomicE, exprSimpleB, exprSimpleB_rename, hs.1]; exact ⟨rfl, rfl⟩, ?_, ?_⟩
  · show max (tyFinMax _) (max (exprMaxC sE) (exprMaxC _)) ≤ 2 ^ 32
    rw [exprMaxC_rename]; exact max_le (Nat.zero_le _) (max_le hs.2.1 (Nat.zero_le _))
  · show exprLND sE + exprLND _ ≤ 0
    rw [exprLND_rename]; exact hs.2.2

private theorem exprSimpleOK_mono {M₁ M₂ D₁ D₂ : ℕ} (hM : M₁ ≤ M₂) (hD : D₁ ≤ D₂)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ t}
    (h : ExprSimpleOK M₁ D₁ e) : ExprSimpleOK M₂ D₂ e :=
  ⟨h.1, le_trans h.2.1 hM, le_trans h.2.2 hD⟩

private theorem exprSimpleOK_var {M : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (v : Var Γ t) : ExprSimpleOK M 0 (.var v) :=
  ⟨rfl, Nat.zero_le _, le_rfl⟩

private theorem exprSimpleOK_nat {M c : ℕ} (hc : c ≤ M) {Γ : List (Ty pqAtomicSig)} :
    ExprSimpleOK M 0 (.nat c : Expr pqAtomicOps Γ .nat) :=
  ⟨rfl, hc, le_rfl⟩

private theorem exprSimpleOK_fst {M D : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.prod a b)} (he : ExprSimpleOK M D e) :
    ExprSimpleOK M D (.fst e) := he

private theorem exprSimpleOK_snd {M D : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.prod a b)} (he : ExprSimpleOK M D e) :
    ExprSimpleOK M D (.snd e) := he

private theorem exprSimpleOK_pair {M Da Db : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {ea : Expr pqAtomicOps Γ a} {eb : Expr pqAtomicOps Γ b}
    (ha : ExprSimpleOK M Da ea) (hb : ExprSimpleOK M Db eb) :
    ExprSimpleOK M (max Da Db) (.pair ea eb) :=
  ⟨by simp [exprSimpleB, ha.1, hb.1], max_le ha.2.1 hb.2.1, max_le_max ha.2.2 hb.2.2⟩

private theorem exprSimpleOK_lt {M Da Db : ℕ} {Γ : List (Ty pqAtomicSig)}
    {ea eb : Expr pqAtomicOps Γ .nat}
    (ha : ExprSimpleOK M Da ea) (hb : ExprSimpleOK M Db eb) :
    ExprSimpleOK M (max Da Db) (.lt ea eb) :=
  ⟨by simp [exprSimpleB, ha.1, hb.1], max_le ha.2.1 hb.2.1, max_le_max ha.2.2 hb.2.2⟩

private theorem exprSimpleOK_eqN {M Da Db : ℕ} {Γ : List (Ty pqAtomicSig)}
    {ea eb : Expr pqAtomicOps Γ .nat}
    (ha : ExprSimpleOK M Da ea) (hb : ExprSimpleOK M Db eb) :
    ExprSimpleOK M (max Da Db) (.eqN ea eb) :=
  ⟨by simp [exprSimpleB, ha.1, hb.1], max_le ha.2.1 hb.2.1, max_le_max ha.2.2 hb.2.2⟩

private theorem exprSimpleOK_tget {M Da Db : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {ea : Expr pqAtomicOps Γ (.tbl t)} {eb : Expr pqAtomicOps Γ .nat}
    (ha : ExprSimpleOK M Da ea) (hb : ExprSimpleOK M Db eb) :
    ExprSimpleOK M (max Da Db) (.tget ea eb) :=
  ⟨by simp [exprSimpleB, ha.1, hb.1], max_le ha.2.1 hb.2.1, max_le_max ha.2.2 hb.2.2⟩

private theorem exprSimpleOK_tset {M Dc Da Db : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {ec : Expr pqAtomicOps Γ (.tbl t)} {ea : Expr pqAtomicOps Γ .nat} {eb : Expr pqAtomicOps Γ t}
    (hc : ExprSimpleOK M Dc ec) (ha : ExprSimpleOK M Da ea) (hb : ExprSimpleOK M Db eb) :
    ExprSimpleOK M (max Dc (max Da Db)) (.tset ec ea eb) :=
  ⟨by simp [exprSimpleB, hc.1, ha.1, hb.1],
   max_le hc.2.1 (max_le ha.2.1 hb.2.1),
   max_le_max hc.2.2 (max_le_max ha.2.2 hb.2.2)⟩

private theorem exprSimpleOK_ite {M Dc Da Db : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {ec : Expr pqAtomicOps Γ .bool} {ea eb : Expr pqAtomicOps Γ t}
    (hc : ExprSimpleOK M Dc ec) (ha : ExprSimpleOK M Da ea) (hb : ExprSimpleOK M Db eb) :
    ExprSimpleOK M (max Dc (max Da Db)) (.ite ec ea eb) :=
  ⟨by simp [exprSimpleB, hc.1, ha.1, hb.1],
   max_le hc.2.1 (max_le ha.2.1 hb.2.1),
   max_le_max hc.2.2 (max_le_max ha.2.2 hb.2.2)⟩

private theorem exprSimpleOK_add_nat {M D c : ℕ} (hc : c ≤ M) {Γ : List (Ty pqAtomicSig)}
    {ea : Expr pqAtomicOps Γ .nat} (ha : ExprSimpleOK M D ea) :
    ExprSimpleOK M (D + c) (.add ea (.nat c)) :=
  ⟨by simp [exprSimpleB, natLit?, ha.1], max_le ha.2.1 hc,
   by dsimp only [exprLND, natLit?, Option.getD]; exact Nat.add_le_add_right ha.2.2 c⟩

private theorem exprSimpleOK_letE {M De Db : ℕ} {Γ : List (Ty pqAtomicSig)} {u t : Ty pqAtomicSig}
    (huB : tyByteOK u = true) (huF : tyFinMax u ≤ M)
    {e : Expr pqAtomicOps Γ u} {b : Expr pqAtomicOps (u :: Γ) t}
    (he : ExprSimpleOK M De e) (hb : ExprSimpleOK M Db b) :
    ExprSimpleOK M (De + Db) (.letE e b) :=
  ⟨by simp [exprSimpleB, huB, he.1, hb.1],
   max_le huF (max_le he.2.1 hb.2.1),
   Nat.add_le_add he.2.2 hb.2.2⟩

private theorem compSimpleOK_ite {M Db Dc Dd : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps pqPrimIface Γ t}
    (hb : ExprSimpleOK M Db b) (hc : CompSimpleOK M Dc c) (hd : CompSimpleOK M Dd d) :
    CompSimpleOK M (max Db (max Dc Dd)) (.ite b c d) :=
  ⟨by simp [compSimpleB, hb.1, hc.1, hd.1],
   max_le hb.2.1 (max_le hc.2.1 hd.2.1),
   max_le_max hb.2.2 (max_le_max hc.2.2 hd.2.2)⟩

private theorem compSimpleOK_iter {M De Dbody : ℕ} (m : ℕ) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (htB : tyByteOK t = true) (htF : tyFinMax t ≤ M)
    {e : Expr pqAtomicOps Γ t} {body : Comp pqAtomicOps pqPrimIface (t :: Γ) t}
    (he : ExprSimpleOK M De e) (hb : CompSimpleOK M Dbody body) :
    CompSimpleOK M (De + m * Dbody) (.iter m e body) :=
  ⟨by simp [compSimpleB, htB, he.1, hb.1],
   max_le htF (max_le he.2.1 hb.2.1),
   Nat.add_le_add he.2.2 (Nat.mul_le_mul_left m hb.2.2)⟩

private theorem compSimpleOK_foldM {M Dl Dz Df : ℕ} (m : ℕ) {Γ : List (Ty pqAtomicSig)}
    {u t : Ty pqAtomicSig} (htB : tyByteOK t = true) (htF : tyFinMax t ≤ M)
    {l : Expr pqAtomicOps Γ (.list u)} {z : Expr pqAtomicOps Γ t}
    {f : Comp pqAtomicOps pqPrimIface (u :: t :: Γ) t}
    (hl : ExprSimpleOK M Dl l) (hz : ExprSimpleOK M Dz z) (hf : CompSimpleOK M Df f) :
    CompSimpleOK M (max Dl Dz + m * Df) (.foldM m l z f) :=
  ⟨by simp [compSimpleB, htB, hl.1, hz.1, hf.1],
   max_le htF (max_le hl.2.1 (max_le hz.2.1 hf.2.1)),
   Nat.add_le_add (max_le_max hl.2.2 hz.2.2) (Nat.mul_le_mul_left m hf.2.2)⟩

private theorem exprSimpleOK_nodeHeightE {M D1 D2 : ℕ} {Γ : List (Ty pqAtomicSig)}
    {sh : Expr pqAtomicOps Γ (.tbl Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlShapeTy)}
    {idE : Expr pqAtomicOps Γ .nat}
    (h1 : ExprSimpleOK M D1 sh) (h2 : ExprSimpleOK M D2 idE) :
    ExprSimpleOK M (max D1 D2)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.nodeHeightE sh idE) :=
  exprSimpleOK_snd (exprSimpleOK_snd (exprSimpleOK_tget h1 h2))

private theorem exprSimpleOK_mkShapeNodeE {M D1 D2 D3 : ℕ} {Γ : List (Ty pqAtomicSig)}
    {l r h : Expr pqAtomicOps Γ .nat}
    (h1 : ExprSimpleOK M D1 l) (h2 : ExprSimpleOK M D2 r) (h3 : ExprSimpleOK M D3 h) :
    ExprSimpleOK M (max D1 (max D2 D3))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.mkShapeNodeE l r h) :=
  exprSimpleOK_pair h1 (exprSimpleOK_pair h2 h3)

private theorem exprSimpleOK_joinHeightE {M D1 D2 : ℕ} (hM : 1 ≤ M) {Γ : List (Ty pqAtomicSig)}
    {a b : Expr pqAtomicOps Γ .nat}
    (ha : ExprSimpleOK M D1 a) (hb : ExprSimpleOK M D2 b) :
    ExprSimpleOK M (max D1 D2 + 1)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.joinHeightE a b) := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.joinHeightE
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.maxNatE
  exact exprSimpleOK_mono le_rfl (by omega)
    (exprSimpleOK_add_nat hM (exprSimpleOK_ite (exprSimpleOK_lt ha hb) hb ha))

private theorem exprSimpleOK_avlRebalanceStepE {Γ : List (Ty pqAtomicSig)}
    {item : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy}
    {acc : Expr pqAtomicOps Γ (.prod .nat (.tbl Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlShapeTy))}
    (hi : ExprSimpleOK (2 ^ 32) 0 item) (ha : ExprSimpleOK (2 ^ 32) 0 acc) :
    ExprSimpleOK (2 ^ 32) 2
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlRebalanceStepE item acc) := by
  have hM1 : 1 ≤ 2 ^ 32 := by decide
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlRebalanceStepE
  simple_ok_walk

private theorem compSimpleOK_samplePbytes32C {Γ : List (Ty pqAtomicSig)} :
    CompSimpleOK (2 ^ 32) 0
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.samplePbytes32C
        (I := pqPrimIface) rfl (Γ := Γ)) := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.samplePbytes32C
  exact (compSimpleOK_bind rfl (Nat.zero_le _) ⟨rfl, Nat.zero_le _, le_rfl⟩
    ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl le_rfl

private theorem compSimpleOK_sampleDrKey96AtomicC {Γ : List (Ty pqAtomicSig)} :
    CompSimpleOK (2 ^ 32) 0
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC
        (I := pqPrimIface) rfl (Γ := Γ)) := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC
  exact (compSimpleOK_bind rfl (Nat.zero_le _) compSimpleOK_samplePbytes32C
    (compSimpleOK_bind rfl (Nat.zero_le _) compSimpleOK_samplePbytes32C
      (compSimpleOK_bind rfl (Nat.zero_le _) compSimpleOK_samplePbytes32C
        (compSimpleOK_ret ⟨rfl, Nat.zero_le _, le_rfl⟩)))).mono le_rfl le_rfl

private theorem compSimpleOK_avlSearchB192C (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    {tblE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roAvlTy}
    {keyE : Expr pqAtomicOps Γ (B 192)}
    (ht : ExprSimpleOK (2 ^ 32) 0 tblE) (hk : ExprSimpleOK (2 ^ 32) 0 keyE) :
    CompSimpleOK (2 ^ 32) (2 * bits cap)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C
        (I := pqPrimIface) cap tblE keyE) := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C
  refine (compSimpleOK_bind (D₁ := 0) (D₂ := 2 * bits cap) rfl (Nat.zero_le _)
    (compSimpleOK_ret (exprSimpleOK_mono (D₂ := 0) le_rfl (by decide) (exprSimpleOK_pair ht hk)))
    ((compSimpleOK_bind (D₁ := 0 + 2 * bits cap * 1) (D₂ := 0) rfl (Nat.zero_le _)
      (compSimpleOK_iter (2 * bits cap) rfl (Nat.zero_le _) (De := 0) (Dbody := 1)
        ⟨rfl, Nat.zero_le _, le_rfl⟩
        ⟨rfl, Nat.zero_le _, (rfl : compLND _ = 1).le⟩)
      ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl (by omega))).mono le_rfl (by omega)

private theorem compSimpleOK_avlInsertAtPathC (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    {tblE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roAvlTy}
    {pathE : Expr pqAtomicOps Γ (.list Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy)}
    {keyE : Expr pqAtomicOps Γ (B 192)} {valE : Expr pqAtomicOps Γ (drKeyT (ℓ := 0) (Pt := Empty))}
    (ht : ExprSimpleOK (2 ^ 32) 0 tblE) (hp : ExprSimpleOK (2 ^ 32) 0 pathE)
    (hk : ExprSimpleOK (2 ^ 32) 0 keyE) (hv : ExprSimpleOK (2 ^ 32) 0 valE) :
    CompSimpleOK (2 ^ 32) (4 * bits cap + 1)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC
        (I := pqPrimIface) cap tblE pathE keyE valE) := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC
  refine (compSimpleOK_bind (D₁ := 0) (D₂ := 4 * bits cap + 1) rfl (Nat.zero_le _)
    (compSimpleOK_ret (exprSimpleOK_mono (D₂ := 0) le_rfl (by decide)
      (exprSimpleOK_pair (exprSimpleOK_pair ht hp) (exprSimpleOK_pair hk hv))))
    ((compSimpleOK_bind (D₁ := 1) (D₂ := 4 * bits cap) rfl (Nat.zero_le _)
      ⟨rfl, by show 1 ≤ 2 ^ 32; decide, le_rfl⟩
      ((compSimpleOK_bind (D₁ := max 0 0 + 2 * bits cap * 2) (D₂ := 0) rfl (Nat.zero_le _)
        (compSimpleOK_foldM (2 * bits cap) rfl (Nat.zero_le _) (Dl := 0) (Dz := 0) (Df := 2)
          ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
          (compSimpleOK_ret (exprSimpleOK_avlRebalanceStepE (exprSimpleOK_var _) (exprSimpleOK_var _))))
        ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl (by omega))).mono le_rfl (by omega))).mono
    le_rfl (by omega)

private theorem compSimpleOK_roShadowQueryC (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    {roListE : Expr pqAtomicOps Γ _} {tblE : Expr pqAtomicOps Γ _} {secE : Expr pqAtomicOps Γ _}
    (h1 : ExprSimpleOK (2 ^ 32) 0 roListE) (h2 : ExprSimpleOK (2 ^ 32) 0 tblE)
    (h3 : ExprSimpleOK (2 ^ 32) 0 secE) :
    CompSimpleOK (2 ^ 32) (16 * bits cap + 16)
      (roShadowQueryC tlPrimKeyInd cap roListE tblE secE) := by
  unfold roShadowQueryC
  have h4 : ExprSimpleOK (2 ^ 32) 0
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop (.pbytesToBytes 192) secE) :=
    ⟨by simp [exprSimpleB, opSimpleB, h3.1]; decide, max_le (Nat.zero_le _) h3.2.1, h3.2.2⟩
  refine (compSimpleOK_bind (D₁ := 0) (D₂ := 2 * bits cap + (4 * bits cap + 2)) rfl (Nat.zero_le _)
    (compSimpleOK_ret (exprSimpleOK_mono (D₂ := 0) le_rfl (by decide)
      (exprSimpleOK_pair h1 (exprSimpleOK_pair h2 (exprSimpleOK_pair h3 h4)))))
    ((compSimpleOK_bind (D₁ := 2 * bits cap) (D₂ := 0 + (4 * bits cap + 2)) rfl (Nat.zero_le _)
      (compSimpleOK_avlSearchB192C cap ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩)
      (compSimpleOK_caseOpt rfl (Nat.zero_le _) (D_e := 0) (D := 4 * bits cap + 2)
        ⟨rfl, Nat.zero_le _, le_rfl⟩
        ((compSimpleOK_bind (D₁ := 0) (D₂ := (4 * bits cap + 1) + 1) rfl (Nat.zero_le _)
          compSimpleOK_sampleDrKey96AtomicC
          (compSimpleOK_bind (D₁ := 4 * bits cap + 1) (D₂ := 1) rfl (Nat.zero_le _)
            (compSimpleOK_avlInsertAtPathC cap ⟨rfl, Nat.zero_le _, le_rfl⟩
              ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩)
            (compSimpleOK_ret (show ExprSimpleOK (2 ^ 32) 1 _ from ⟨rfl, Nat.zero_le _, le_rfl⟩)))).mono le_rfl (by omega))
        ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩)).mono le_rfl (by omega))).mono le_rfl (by omega)

private theorem tyFinMax_shcrKindSt : tyFinMax shcrKindStTy = 0 := rfl
private theorem tyFinMax_keyIndR (S : Setup) : tyFinMax ((pqKeyIndCodec S).R) = 0 := rfl

private theorem tyFinMax_sidT_le {S : Setup} (hS : SetupFits32 S) :
    tyFinMax (sidT (ℓ := 0) (Pt := Empty) S) ≤ 2 ^ 32 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hS
  show max (max S.N_id S.N_send_opk) (max (max S.N_id S.N_send_no_opk)
    (max (max S.N_id (max S.N_recv S.N_opk)) (max S.N_id (max S.N_recv S.N_no_opk)))) ≤ 2 ^ 32
  omega

theorem compSimpleOK_dispatch {S : Setup} (hS : SetupFits32 S) {D : ℕ}
    {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (hq : ExprSimpleOK (2 ^ 32) 0 qE)
    (a1 a2 : Comp pqAtomicOps pqPrimIface (.base (.fin S.N_id) :: Γ) R)
    (a3 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (a4 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: Γ) R)
    (a5 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a6 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a7 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a8 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a9 : Comp pqAtomicOps pqPrimIface (sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a10 : Comp pqAtomicOps pqPrimIface (PB 192 :: Γ) R) (a11 : Comp pqAtomicOps pqPrimIface (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps pqPrimIface (sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a13 : Comp pqAtomicOps pqPrimIface (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps pqPrimIface (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (h1 : CompSimpleOK (2 ^ 32) D a1) (h2 : CompSimpleOK (2 ^ 32) D a2)
    (h3 : CompSimpleOK (2 ^ 32) D a3) (h4 : CompSimpleOK (2 ^ 32) D a4)
    (h5 : CompSimpleOK (2 ^ 32) D a5) (h6 : CompSimpleOK (2 ^ 32) D a6)
    (h7 : CompSimpleOK (2 ^ 32) D a7) (h8 : CompSimpleOK (2 ^ 32) D a8)
    (h9 : CompSimpleOK (2 ^ 32) D a9) (h10 : CompSimpleOK (2 ^ 32) D a10)
    (h11 : CompSimpleOK (2 ^ 32) D a11) (h12 : CompSimpleOK (2 ^ 32) D a12)
    (h13 : CompSimpleOK (2 ^ 32) D a13) (h14 : CompSimpleOK (2 ^ 32) D a14) :
    CompSimpleOK (2 ^ 32) D (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14) := by
  have hs := tyFinMax_sidT_le hS; obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hS
  have csum : ∀ {Δ : List (Ty pqAtomicSig)} {u v : Ty pqAtomicSig}
      (e : Expr pqAtomicOps Δ (.sum u v)) (l : Comp pqAtomicOps pqPrimIface (u :: Δ) R)
      (r : Comp pqAtomicOps pqPrimIface (v :: Δ) R),
      tyByteOK u = true → tyByteOK v = true → tyFinMax u ≤ 2 ^ 32 → tyFinMax v ≤ 2 ^ 32 →
      ExprSimpleOK (2 ^ 32) 0 e → CompSimpleOK (2 ^ 32) D l → CompSimpleOK (2 ^ 32) D r →
      CompSimpleOK (2 ^ 32) D (.caseSum e l r) :=
    fun _ _ _ huB hvB huF hvF he hl hr =>
      (compSimpleOK_caseSum (D_e := 0) (D := D) huB hvB huF hvF he hl hr).mono le_rfl (Nat.zero_add D).le
  have hzero : (0 : ℕ) ≤ 2 ^ 32 := Nat.zero_le _
  have r := fun {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {ξ : ∀ {u}, Var Δ₁ u → Var Δ₂ u} {c : Comp pqAtomicOps pqPrimIface Δ₁ R}
      (hc : CompSimpleOK (2 ^ 32) D c) => compSimpleOK_rename ξ hc
  dsimp only [dispatchKeyIndQ]
  refine csum qE _ _ rfl rfl f1 ?_ hq h1 (csum .v0 _ _ rfl rfl f1 ?_ ⟨rfl, hzero, le_rfl⟩ (r h2)
    (csum .v0 _ _ rfl rfl ?_ ?_ ⟨rfl, hzero, le_rfl⟩ (r (r h3))
    (csum .v0 _ _ rfl rfl ?_ ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r h4)))
    (csum .v0 _ _ rfl rfl ?_ ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r h5))))
    (csum .v0 _ _ rfl rfl ?_ ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r h6)))))
    (csum .v0 _ _ rfl rfl ?_ ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r (r h7))))))
    (csum .v0 _ _ rfl rfl ?_ ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r (r (r h8)))))))
    (csum .v0 _ _ rfl rfl hs ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r (r (r (r h9))))))))
    (csum .v0 _ _ rfl rfl hzero ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r (r (r (r (r h10)))))))))
    (csum .v0 _ _ rfl rfl hzero ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r (r (r (r (r (r h11))))))))))
    (csum .v0 _ _ rfl rfl hs ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r (r (r (r (r (r (r h12)))))))))))
    (csum .v0 _ _ rfl rfl hzero ?_ ⟨rfl, hzero, le_rfl⟩ (r (r (r (r (r (r (r (r (r (r (r (r h13))))))))))))
      (r (r (r (r (r (r (r (r (r (r (r (r h14)))))))))))))))))))))))) <;>
    (simp only [tyFinMax]; repeat (first | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact hzero | refine Nat.max_le.mpr ⟨?_, ?_⟩))

/-! ### 3c. `CompSimpleOK` on All 6 Phases, `KiShcrWidthHyps`, and `clampPhase` `compFitsW` -/

section PhaseSimpleOK

open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename_eval finSidToNatExpr liftRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE finPairToNatE finTripleToNatE initPayToNatE keyIndSentinel keyIndSentinel_le
   shcrActiveGenSpkLeg shcrChDoneLeg shcrCorruptLeg shcrExtractLeg shcrGenOpkLeg
   shcrInitPrin1KeyLeg shcrRegKeyLeg shcrResumePreRoC shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg
   shcrSetRoRespC shcrTestLeg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAcceptPostRoCH shcrAcceptPreRoCH shcrInitiatePostRoCH shcrInitiatePreRoCH
   shcrResumePostRoCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)

private theorem simpleOK_leg_initPrin (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_corrupt (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrCorruptLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_genSpk (S : Setup) (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrActiveGenSpkLeg S K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_genOpk (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrGenOpkLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_test (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrTestLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_setRo :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd shcrSetRoRespC) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_revDh (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrRevDhLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_revSess (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrRevSessLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_regKey :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd shcrRegKeyLeg) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_revSpk (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrRevSpkLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_chDone :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd shcrChDoneLeg) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_extract (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrExtractLeg K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_resPre :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd shcrResumePreRoC) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_resPost (S : Setup) (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrResumePostRoCH S K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_tryPause (S : Setup) (K : ℕ) (opk : Bool) :
    CompSimpleOK (2 ^ 32) 16
      (mapComp tlPrimKeyInd (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.tryPauseHC S K opk
        (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
        (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
               _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero)) := by
  cases opk <;> exact CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_initPre (S : Setup) (K : ℕ) (opk : Bool) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrInitiatePreRoCH S K opk)) := by
  cases opk <;> exact CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_initPost (S : Setup) (K : ℕ) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrInitiatePostRoCH S K)) :=
  CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_accPre (S : Setup) (K : ℕ) (opk : Bool) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrAcceptPreRoCH S K opk)) := by
  cases opk <;> exact CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem simpleOK_leg_accPost (S : Setup) (K : ℕ) (opk : Bool) :
    CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd (shcrAcceptPostRoCH S K opk)) := by
  cases opk <;> exact CompSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)

private theorem exprSimpleOK_pair0 {M : ℕ} {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {a : Expr pqAtomicOps Γ A} {b : Expr pqAtomicOps Γ B}
    (ha : ExprSimpleOK M 0 a) (hb : ExprSimpleOK M 0 b) :
    ExprSimpleOK M 0 (.pair a b) := by
  refine ⟨by show (exprSimpleB a && exprSimpleB b) = true; rw [ha.1, hb.1]; rfl,
    max_le ha.2.1 hb.2.1, max_le_max ha.2.2 hb.2.2⟩

private theorem exprSimpleOK_inl {M : ℕ} {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {a : Expr pqAtomicOps Γ A} (ha : ExprSimpleOK M 0 a) :
    ExprSimpleOK M 0 (.inl a : Expr pqAtomicOps Γ (.sum A B)) := ha

private theorem exprSimpleOK_inr {M : ℕ} {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ B} (hb : ExprSimpleOK M 0 b) :
    ExprSimpleOK M 0 (.inr b : Expr pqAtomicOps Γ (.sum A B)) := hb

private theorem exprSimpleOK_caseSum0 {M : ℕ} {Γ : List (Ty pqAtomicSig)}
    {u v t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum u v))
    (l : Expr pqAtomicOps (u :: Γ) t) (r : Expr pqAtomicOps (v :: Γ) t)
    (huB : tyByteOK u = true) (hvB : tyByteOK v = true)
    (huF : tyFinMax u ≤ M) (hvF : tyFinMax v ≤ M)
    (he : ExprSimpleOK M 0 e) (hl : ExprSimpleOK M 0 l) (hr : ExprSimpleOK M 0 r) :
    ExprSimpleOK M 0 (.caseSum e l r) := by
  refine ⟨?_, ?_, ?_⟩
  · show (tyByteOK u && tyByteOK v && exprSimpleB e && exprSimpleB l && exprSimpleB r) = true
    rw [huB, hvB, he.1, hl.1, hr.1]; rfl
  · dsimp only [exprMaxC]
    exact max_le (max_le huF hvF) (max_le he.2.1 (max_le hl.2.1 hr.2.1))
  · dsimp only [exprLND]
    have := he.2.2; have := hl.2.2; have := hr.2.2; omega

private theorem exprSimpleOK_finVal {N : ℕ} (hN : N ≤ 2 ^ 32) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.base (.fin N))) (he : ExprSimpleOK (2 ^ 32) 0 e) :
    ExprSimpleOK (2 ^ 32) 0 (Expr.op (AtomicPureOp.finVal N) e) := by
  refine ⟨?_, ?_, he.2.2⟩
  · show (opSimpleB (AtomicPureOp.finVal N) && exprSimpleB e) = true
    rw [he.1]; rfl
  · dsimp only [Computational.Proofs.WordRAM.Compile.NatRangePq.pbW,
      exprMaxC, opConstNeed, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      AtomicPureOp.dom, AtomicPureOp.cod, tyFinMax]
    exact max_le (max_le hN (max_le hN (Nat.zero_le _))) he.2.1

private theorem exprSimpleOK_finPair {n1 n2 : ℕ} (h1 : n1 ≤ 2 ^ 32) (h2 : n2 ≤ 2 ^ 32)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (.base (.fin n1)) (.base (.fin n2))))
    (he : ExprSimpleOK (2 ^ 32) 0 e) :
    ExprSimpleOK (2 ^ 32) 0 (finPairToNatE n1 n2 e) :=
  exprSimpleOK_pair0
    (exprSimpleOK_finVal h1 (.fst e) ⟨he.1, he.2.1, he.2.2⟩)
    (exprSimpleOK_finVal h2 (.snd e) ⟨he.1, he.2.1, he.2.2⟩)

private theorem exprSimpleOK_finTriple {n1 n2 n3 : ℕ} (h1 : n1 ≤ 2 ^ 32) (h2 : n2 ≤ 2 ^ 32)
    (h3 : n3 ≤ 2 ^ 32) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (.base (.fin n1)) (.prod (.base (.fin n2)) (.base (.fin n3)))))
    (he : ExprSimpleOK (2 ^ 32) 0 e) :
    ExprSimpleOK (2 ^ 32) 0 (finTripleToNatE n1 n2 n3 e) :=
  exprSimpleOK_pair0
    (exprSimpleOK_finVal h1 (.fst e) ⟨he.1, he.2.1, he.2.2⟩)
    (exprSimpleOK_finPair h2 h3 (.snd e) ⟨he.1, he.2.1, he.2.2⟩)

private theorem exprSimpleOK_initPay {N_s : ℕ} {S : Setup} (hI : S.N_id ≤ 2 ^ 32)
    (hN : N_s ≤ 2 ^ 32) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))))
    (he : ExprSimpleOK (2 ^ 32) 0 e) :
    ExprSimpleOK (2 ^ 32) 0 (initPayToNatE N_s S e) :=
  exprSimpleOK_pair0
    (exprSimpleOK_finVal hI (.fst e) ⟨he.1, he.2.1, he.2.2⟩)
    (exprSimpleOK_pair0
      (exprSimpleOK_finVal hN (.fst (.snd e)) ⟨he.1, he.2.1, he.2.2⟩)
      ⟨he.1, he.2.1, he.2.2⟩)

private theorem exprSimpleOK_accPay {N_o : ℕ} {S : Setup} (hI : S.N_id ≤ 2 ^ 32)
    (hR : S.N_recv ≤ 2 ^ 32) (hO : N_o ≤ 2 ^ 32) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))))
    (he : ExprSimpleOK (2 ^ 32) 0 e) :
    ExprSimpleOK (2 ^ 32) 0 (accPayToNatE N_o S e) :=
  exprSimpleOK_pair0
    (exprSimpleOK_finVal hI (.fst e) ⟨he.1, he.2.1, he.2.2⟩)
    (exprSimpleOK_pair0
      (exprSimpleOK_finVal hR (.fst (.snd e)) ⟨he.1, he.2.1, he.2.2⟩)
      (exprSimpleOK_pair0
        (exprSimpleOK_finVal hO (.fst (.snd (.snd e))) ⟨he.1, he.2.1, he.2.2⟩)
        ⟨he.1, he.2.1, he.2.2⟩))

private theorem exprSimpleOK_finSid {S : Setup} (hS : SetupFits32 S) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (sidT (ℓ := 0) (Pt := Empty) S))
    (he : ExprSimpleOK (2 ^ 32) 0 e) :
    ExprSimpleOK (2 ^ 32) 0 (finSidToNatExpr S e) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hS
  have hv0 : ∀ {A : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)},
      ExprSimpleOK (2 ^ 32) 0 (.v0 : Expr pqAtomicOps (A :: Δ) A) :=
    fun {_} {_} => ⟨rfl, Nat.zero_le _, le_rfl⟩
  dsimp only [finSidToNatExpr]
  refine exprSimpleOK_caseSum0 e _ _ rfl rfl (max_le f1 f5)
    (max_le (max_le f1 f6) (max_le (max_le f1 (max_le f2 f3)) (max_le f1 (max_le f2 f4))))
    he (exprSimpleOK_inl (exprSimpleOK_finPair f1 f5 .v0 hv0)) ?_
  refine exprSimpleOK_caseSum0 .v0 _ _ rfl rfl (max_le f1 f6)
    (max_le (max_le f1 (max_le f2 f3)) (max_le f1 (max_le f2 f4)))
    hv0 (exprSimpleOK_inr (exprSimpleOK_inl (exprSimpleOK_finPair f1 f6 .v0 hv0))) ?_
  exact exprSimpleOK_caseSum0 .v0 _ _ rfl rfl
    (max_le f1 (max_le f2 f3)) (max_le f1 (max_le f2 f4)) hv0
    (exprSimpleOK_inr (exprSimpleOK_inr (exprSimpleOK_inl
      (exprSimpleOK_finTriple f1 f2 f3 .v0 hv0))))
    (exprSimpleOK_inr (exprSimpleOK_inr (exprSimpleOK_inr
      (exprSimpleOK_finTriple f1 f2 f4 .v0 hv0))))

private theorem compSimpleOK_liftLegArm (S : Setup) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (hPB : tyByteOK (embedTy P) = true) (hPF : tyFinMax (embedTy P) ≤ 2 ^ 32)
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (hpay : ExprSimpleOK (2 ^ 32) 0 payE)
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (hleg : CompSimpleOK (2 ^ 32) 16 (mapComp tlPrimKeyInd leg)) :
    CompSimpleOK (2 ^ 32) 16 (shcrLiftLegArmK S payE leg) := by
  unfold shcrLiftLegArmK
  refine (compSimpleOK_bind (D₁ := 16) (D₂ := 0) (by rfl) (by decide) ?_ ?_).mono le_rfl (by omega)
  · exact (compSimpleOK_runAt2 (Da := 0) (Db := 0) (Dc := 16) (by rfl) hPB (by decide) hPF
      ⟨rfl, Nat.zero_le _, le_rfl⟩ hpay hleg).mono le_rfl (by omega)
  · exact ⟨rfl, Nat.zero_le _, le_rfl⟩

private theorem compSimpleOK_roArm (S : Setup) (capRo : ℕ) :
    CompSimpleOK (2 ^ 32) (16 * bits capRo + 32) (shcrRoArmK S capRo) := by
  unfold shcrRoArmK
  refine (compSimpleOK_bind (D₁ := 16 * bits capRo + 16) (D₂ := 16) (by rfl) (by decide)
    (compSimpleOK_roShadowQueryC capRo
      (exprSimpleOK_shcrRoListAtomicE (.fst .v1) ⟨rfl, Nat.zero_le _, le_rfl⟩)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩) ?_).mono le_rfl (by omega)
  exact (compSimpleOK_bind (D₁ := 16) (D₂ := 0) (by rfl) (by decide)
    (compSimpleOK_runAt3 (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
      simpleOK_leg_setRo)
    ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl (by omega)

private theorem compSimpleOK_initArmPost {S : Setup} (hS : SetupFits32 S)
    (K_on capRo N_s : ℕ) (hN : N_s ≤ 2 ^ 32) (opk : Bool) :
    CompSimpleOK (2 ^ 32) (16 * bits capRo + 64)
      (shcrInitArmPostKH S K_on capRo N_s opk) := by
  unfold shcrInitArmPostKH
  refine (compSimpleOK_bind (D₁ := 16) (D₂ := 16 * bits capRo + 48) (by rfl) (by decide) ?_ ?_).mono
    le_rfl (by omega)
  · exact (compSimpleOK_runAt2 (Da := 0) (Db := 0) (Dc := 16) (by rfl) (by rfl) (by decide) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩
      (exprSimpleOK_initPay hS.1 hN .v0 ⟨rfl, Nat.zero_le _, le_rfl⟩)
      (simpleOK_leg_initPre S K_on opk)).mono le_rfl (by omega)
  · refine (compSimpleOK_caseSum (D_e := 0) (D := 16 * bits capRo + 48) (by rfl) (by rfl)
      (by decide) (by decide) ⟨rfl, Nat.zero_le _, le_rfl⟩
      ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩ ?_).mono le_rfl (by omega)
    refine (compSimpleOK_bind (D₁ := 16 * bits capRo + 16) (D₂ := 16) (by rfl) (by decide)
      (compSimpleOK_roShadowQueryC capRo
        (exprSimpleOK_shcrRoListAtomicE (.fst .v3) ⟨rfl, Nat.zero_le _, le_rfl⟩)
        ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩) ?_).mono le_rfl (by omega)
    exact (compSimpleOK_bind (D₁ := 16) (D₂ := 0) (by rfl) (by decide)
      (compSimpleOK_runAt4 (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide)
        (by decide) ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
        ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩ (simpleOK_leg_initPost S K_on))
      ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl (by omega)

private theorem compSimpleOK_initArmPre {S : Setup} (hS : SetupFits32 S)
    (K_on capRo N_s : ℕ) (hN : N_s ≤ 2 ^ 32) (opk : Bool) :
    CompSimpleOK (2 ^ 32) (16 * bits capRo + 80)
      (shcrInitArmPreKH S K_on capRo N_s opk) := by
  have hRS : tyFinMax ((pqKeyIndCodec S).R.prod shcrKindStTy) ≤ 2 ^ 32 := by
    show max (tyFinMax ((pqKeyIndCodec S).R)) (tyFinMax shcrKindStTy) ≤ 2 ^ 32
    rw [tyFinMax_keyIndR, tyFinMax_shcrKindSt]; decide
  unfold shcrInitArmPreKH
  refine (compSimpleOK_bind (D₁ := 16) (D₂ := 16 * bits capRo + 64) (by rfl) (by decide) ?_ ?_).mono
    le_rfl (by omega)
  · exact (compSimpleOK_runAt2 (Da := 0) (Db := 0) (Dc := 16) (by rfl) (by rfl) (by decide) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩
      (exprSimpleOK_initPay hS.1 hN .v0 ⟨rfl, Nat.zero_le _, le_rfl⟩)
      (simpleOK_leg_tryPause S K_on opk)).mono le_rfl (by omega)
  · refine (compSimpleOK_caseOpt (D_e := 0) (D := 16 * bits capRo + 64) (by rfl) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ?_ ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩).mono le_rfl (by omega)
    exact (compSimpleOK_bind (D₁ := 16 * bits capRo + 64) (D₂ := 0) (by rfl) hRS
      (compSimpleOK_rename _ (compSimpleOK_initArmPost hS K_on capRo N_s hN opk))
      ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl (by omega)

private theorem compSimpleOK_accArmPost {S : Setup} (hS : SetupFits32 S)
    (K_on capRo N_o : ℕ) (hO : N_o ≤ 2 ^ 32) (opk : Bool) :
    CompSimpleOK (2 ^ 32) (16 * bits capRo + 64)
      (shcrAccArmPostKH S K_on capRo N_o opk) := by
  unfold shcrAccArmPostKH
  refine (compSimpleOK_bind (D₁ := 16) (D₂ := 16 * bits capRo + 48) (by rfl) (by decide) ?_ ?_).mono
    le_rfl (by omega)
  · exact (compSimpleOK_runAt2 (Da := 0) (Db := 0) (Dc := 16) (by rfl) (by rfl) (by decide) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩
      (exprSimpleOK_accPay hS.1 hS.2.1 hO .v0 ⟨rfl, Nat.zero_le _, le_rfl⟩)
      (simpleOK_leg_accPre S K_on opk)).mono le_rfl (by omega)
  · refine (compSimpleOK_caseOpt (D_e := 0) (D := 16 * bits capRo + 48) (by rfl) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩ ?_).mono le_rfl (by omega)
    refine (compSimpleOK_bind (D₁ := 16 * bits capRo + 16) (D₂ := 16) (by rfl) (by decide)
      (compSimpleOK_roShadowQueryC capRo
        (exprSimpleOK_shcrRoListAtomicE (.fst .v3) ⟨rfl, Nat.zero_le _, le_rfl⟩)
        ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩) ?_).mono le_rfl (by omega)
    exact (compSimpleOK_bind (D₁ := 16) (D₂ := 0) (by rfl) (by decide)
      (compSimpleOK_runAt5 (De := 0) (D := 16) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
        ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
        (exprSimpleOK_accPay hS.1 hS.2.1 hO .v3 ⟨rfl, Nat.zero_le _, le_rfl⟩)
        (simpleOK_leg_accPost S K_on opk))
      ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl (by omega)

private theorem compSimpleOK_handleCommon {S : Setup} (hS : SetupFits32 S) (b : QueryBudget) :
    let f := keyIndCoreFuels S b; let D := 16 * bits f.roCap + 80
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)) ∧
    CompSimpleOK (2 ^ 32) D (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true) ∧
    CompSimpleOK (2 ^ 32) D (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)) ∧
    CompSimpleOK (2 ^ 32) D (shcrRoArmK S f.roCap) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg f.M_on)) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg) ∧
    CompSimpleOK (2 ^ 32) D (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on)) := by
  intro f D; have ⟨f1, f2, f3, f4, _, _⟩ := hS
  have hv0 : ∀ {A : Ty pqAtomicSig} {Δ : List (Ty pqAtomicSig)},
      ExprSimpleOK (2 ^ 32) 0 (.v0 : Expr pqAtomicOps (A :: Δ) A) := fun {_} {_} => ⟨rfl, Nat.zero_le _, le_rfl⟩
  exact ⟨(compSimpleOK_liftLegArm S rfl (by decide) _ (exprSimpleOK_finVal f1 .v0 hv0) _ (simpleOK_leg_initPrin f.M_on)).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ (exprSimpleOK_finVal f1 .v0 hv0) _ (simpleOK_leg_corrupt f.M_on)).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ (exprSimpleOK_finPair f1 f2 .v0 hv0) _ (simpleOK_leg_genSpk S f.M_on)).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ (exprSimpleOK_finTriple f1 f2 f3 .v0 hv0) _ (simpleOK_leg_genOpk f.M_on)).mono le_rfl (by omega),
    (compSimpleOK_accArmPost hS f.M_on f.roCap S.N_opk f3 true).mono le_rfl (by omega),
    (compSimpleOK_accArmPost hS f.M_on f.roCap S.N_no_opk f4 false).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ (exprSimpleOK_finSid hS .v0 hv0) _ (simpleOK_leg_test f.M_on)).mono le_rfl (by omega),
    (compSimpleOK_roArm S f.roCap).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ ⟨rfl, Nat.zero_le _, le_rfl⟩ _ (simpleOK_leg_revDh f.M_on)).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ (exprSimpleOK_finSid hS .v0 hv0) _ (simpleOK_leg_revSess f.M_on)).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ hv0 _ simpleOK_leg_regKey).mono le_rfl (by omega),
    (compSimpleOK_liftLegArm S rfl (by decide) _ (exprSimpleOK_finPair f1 f2 .v0 hv0) _ (simpleOK_leg_revSpk f.M_on)).mono le_rfl (by omega)⟩

theorem compSimpleOK_handlePost {S : Setup} (hS : SetupFits32 S) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    CompSimpleOK (2 ^ 32) (16 * bits f.roCap + 80) (shcr1KeyKindHandlePostCH S b) := by
  intro f; rcases compSimpleOK_handleCommon hS b with ⟨h1, h2, h3, h4, h7, h8, h9, h10, h11, h12, h13, h14⟩
  unfold shcr1KeyKindHandlePostCH shcrKindHandlePostCH; dsimp only [↓reduceIte]
  exact compSimpleOK_dispatch hS .v1 ⟨rfl, Nat.zero_le _, le_rfl⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    h1 h2 h3 h4
    ((compSimpleOK_initArmPost hS f.M_on f.roCap S.N_send_opk hS.2.2.2.2.1 true).mono le_rfl (by omega))
    ((compSimpleOK_initArmPost hS f.M_on f.roCap S.N_send_no_opk hS.2.2.2.2.2 false).mono le_rfl (by omega))
    h7 h8 h9 h10 h11 h12 h13 h14

theorem compSimpleOK_handlePre {S : Setup} (hS : SetupFits32 S) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    CompSimpleOK (2 ^ 32) (16 * bits f.roCap + 80) (shcr1KeyKindHandlePreCH S b) := by
  intro f; rcases compSimpleOK_handleCommon hS b with ⟨h1, h2, h3, h4, h7, h8, h9, h10, h11, h12, h13, h14⟩
  have hRS : tyFinMax ((pqKeyIndCodec S).R.prod shcrKindStTy) ≤ 2 ^ 32 := by
    show max (tyFinMax ((pqKeyIndCodec S).R)) (tyFinMax shcrKindStTy) ≤ 2 ^ 32
    rw [tyFinMax_keyIndR, tyFinMax_shcrKindSt]; decide
  have wrap' : ∀ {A B : Ty pqAtomicSig}
      {c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q] (.prod ((pqKeyIndCodec S).R) shcrKindStTy)},
      CompSimpleOK (2 ^ 32) (16 * bits f.roCap + 80) c →
      CompSimpleOK (2 ^ 32) (16 * bits f.roCap + 80) (.bind c (.ret (.inl .v0 : Expr pqAtomicOps _ (.sum _ B)))) :=
    fun hc => (compSimpleOK_bind (D₂ := 0) rfl hRS hc (compSimpleOK_ret (exprSimpleOK_inl (exprSimpleOK_var .zero)))).mono
      le_rfl (by omega)
  unfold shcr1KeyKindHandlePreCH shcrKindHandlePreCH; dsimp only [↓reduceIte]
  exact compSimpleOK_dispatch hS .v1 ⟨rfl, Nat.zero_le _, le_rfl⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (wrap' h1) (wrap' h2) (wrap' h3) (wrap' h4)
    (compSimpleOK_initArmPre hS f.M_on f.roCap S.N_send_opk hS.2.2.2.2.1 true)
    (compSimpleOK_initArmPre hS f.M_on f.roCap S.N_send_no_opk hS.2.2.2.2.2 false)
    (wrap' h7) (wrap' h8) (wrap' h9) (wrap' h10) (wrap' h11) (wrap' h12) (wrap' h13) (wrap' h14)

theorem compSimpleOK_chDone :
    CompSimpleOK (2 ^ 32) 16 shcrKindChDoneC :=
  (compSimpleOK_runAt2 (Da := 0) (Db := 0) (Dc := 16) (by rfl) (by rfl) (by decide) (by decide)
    ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩ simpleOK_leg_chDone).mono
    le_rfl (by omega)

theorem compSimpleOK_resume (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    CompSimpleOK (2 ^ 32) (16 * bits f.roCap + 80) (shcr1KeyKindResumeCH S b) := by
  intro f
  unfold shcr1KeyKindResumeCH shcrKindResumeCH
  dsimp only
  refine (compSimpleOK_bind (D₁ := 16) (D₂ := 16 * bits f.roCap + 32) (by rfl) (by decide)
    (compSimpleOK_runAt3 (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
      simpleOK_leg_resPre) ?_).mono le_rfl (by omega)
  refine (compSimpleOK_bind (D₁ := 16 * bits f.roCap + 16) (D₂ := 16) (by rfl) (by decide)
    (compSimpleOK_roShadowQueryC f.roCap
      (exprSimpleOK_shcrRoListAtomicE (.fst .v1) ⟨rfl, Nat.zero_le _, le_rfl⟩)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩) ?_).mono le_rfl (by omega)
  exact (compSimpleOK_bind (D₁ := 16) (D₂ := 0) (by rfl) (by decide)
    (compSimpleOK_runAt6 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
      (simpleOK_leg_resPost S f.M_on))
    ⟨rfl, Nat.zero_le _, le_rfl⟩).mono le_rfl (by omega)

theorem compSimpleOK_finish (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    CompSimpleOK (2 ^ 32) 16 (shcrKindFinishC f.M_on) := by
  intro f
  unfold shcrKindFinishC
  exact (compSimpleOK_runAt3 (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide)
    ⟨rfl, Nat.zero_le _, le_rfl⟩ ⟨rfl, Nat.zero_le _, le_rfl⟩
    ⟨rfl, Nat.zero_le _, le_rfl⟩ (simpleOK_leg_extract f.M_on)).mono le_rfl (by omega)

/-- Base `Nat`/list ceiling for `shcr1KeyKindInitC S b`: covers `2 ^ 33` (`≥ 6400 * 3650`),
`b.q_total + 1` (`keyIndSentinel`), and `activeSpkCount`/`activeSendCount`. -/
@[expose] def kiShcrNBase (S : Setup) (b : QueryBudget) : ℕ :=
  max (max (_root_.SignalPqxdh.activeSpkCount S b.q_on)
           (_root_.SignalPqxdh.activeSendCount S b.q_on))
      (b.q_total + 2 ^ 33)

/-- Cumulative `LNLe` ceiling across all `≤ b.q_total` pre- and post-pause steps plus
`init`/`resume`/`finish` (`2 * b.q_total + 4` transitions of `compLND ≤ 3000`). -/
@[expose] def kiShcrNTop (S : Setup) (b : QueryBudget) : ℕ :=
  kiShcrNBase S b + 8000 * (b.q_total + 2)

theorem kiShcrNBase_ge_two_pow_32 (S : Setup) (b : QueryBudget) :
    2 ^ 32 ≤ kiShcrNBase S b := by
  unfold kiShcrNBase
  exact le_trans (by decide : 2 ^ 32 ≤ 2 ^ 33) (le_trans (Nat.le_add_left _ _) (le_max_right _ _))

theorem kiShcrNBase_ge_6400_3650 (S : Setup) (b : QueryBudget) :
    6400 * 3650 ≤ kiShcrNBase S b := by
  unfold kiShcrNBase
  exact le_trans (by decide : 6400 * 3650 ≤ 2 ^ 33)
    (le_trans (Nat.le_add_left _ _) (le_max_right _ _))

theorem compSimpleOK_init (S : Setup) (b : QueryBudget) :
    CompSimpleOK (kiShcrNBase S b) 16 (shcr1KeyKindInitC S b) := by
  have hTail : ExprSimpleOK (kiShcrNBase S b) 1
      (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) emptyRoAvlE) :
        Expr pqAtomicOps
          [embedTy (.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy),
           .prod (PB 1568) (PB 3168)]
          (.prod .unit shcrKindStTy)) := by
    have h0 : ExprSimpleOK (2 ^ 32) 1
        (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) emptyRoAvlE) :
          Expr pqAtomicOps
            [embedTy (.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy),
             .prod (PB 1568) (PB 3168)]
            (.prod .unit shcrKindStTy)) :=
      ExprSimpleOK.of_decideB _ (by as_aux_lemma => kernel_rfl)
    exact ⟨h0.1, le_trans h0.2.1 (kiShcrNBase_ge_two_pow_32 S b), h0.2.2⟩
  unfold shcr1KeyKindInitC
  refine (compSimpleOK_bind (D₁ := 0) (D₂ := 1) (by rfl)
    (Nat.zero_le _) ?_ (compSimpleOK_ret hTail)).mono le_rfl (by omega)
  unfold shcr1KeyKindBaseInit
  dsimp only
  split_ifs with h0
  · have hSent : keyIndSentinel S b ≤ kiShcrNBase S b :=
      le_trans (keyIndSentinel_le S b)
        (le_trans (by omega : b.q_total + 1 ≤ b.q_total + 2 ^ 33) (le_max_right _ _))
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBool, mapComp, mapExpr]
    refine (compSimpleOK_bind (D₁ := 0) (D₂ := 0) rfl (Nat.zero_le _)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ?_).mono le_rfl (by omega)
    refine ⟨rfl, ?_, le_rfl⟩
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.scMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptyStE,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v,
      mapExpr, compMaxC, exprMaxC]
    simpa using hSent
  · have hSpk : _root_.SignalPqxdh.activeSpkCount S b.q_on ≤ kiShcrNBase S b :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hSend : _root_.SignalPqxdh.activeSendCount S b.q_on ≤ kiShcrNBase S b :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sIndex,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBool, mapComp, mapExpr]
    refine (compSimpleOK_bind (D₁ := 0) (D₂ := 0) rfl (Nat.zero_le _)
      ⟨rfl, by show max (smpIndexMax _) 0 ≤ kiShcrNBase S b; exact max_le hSpk (Nat.zero_le _),
        le_rfl⟩ ?_).mono le_rfl (by omega)
    refine (compSimpleOK_bind (D₁ := 0) (D₂ := 0) rfl (Nat.zero_le _)
      ⟨rfl, by show max (smpIndexMax _) 0 ≤ kiShcrNBase S b; exact max_le hSend (Nat.zero_le _),
        le_rfl⟩ ?_).mono le_rfl (by omega)
    refine (compSimpleOK_bind (D₁ := 0) (D₂ := 0) rfl (Nat.zero_le _)
      ⟨rfl, Nat.zero_le _, le_rfl⟩ ?_).mono le_rfl (by omega)
    exact ⟨rfl, Nat.zero_le _, le_rfl⟩

/-- **`ramWireMax`-free side-condition bundle for `KeyInd.shcr`:**
replaces `UnboundedSide S b w n` so core `#13` and `#3` theorems hold simultaneously at
Regime A (`w = 64, n = 2 ^ 20`, via `KeyIndBudgetClamped b`) AND Exact Regime B
(`w = 192 ≥ 66, n = 2 ^ 130`, with **ZERO `n ≤ ramWireMax` or `UnboundedSide` dependence**)! -/
structure KiShcrWidthHyps (S : Setup) (b : QueryBudget) (w n : ℕ) : Prop where
  win : RAMWordWindow w
  wire_min : ramWireMin ≤ n
  setup32 : SetupFits32 S
  widthOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n)) (keyIndNIO n)
  clamped_or_w66 : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes.KeyIndBudgetClamped b ∨ 66 ≤ w

theorem KiShcrWidthHyps.ofUnboundedSide {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n)
    (hb : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes.KeyIndBudgetClamped b) :
    KiShcrWidthHyps S b w n :=
  ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2, Or.inl hb⟩

theorem KiShcrWidthHyps.hw64 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : 64 ≤ w := h.win.1

theorem KiShcrWidthHyps.hw192 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : w ≤ 192 := h.win.2

theorem KiShcrWidthHyps.q_total_lt_two_pow_163 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : b.q_total + 1 < 2 ^ 163 := by
  have hT := pqxdhRAMTimeMin_ge S b b.q_ro (keyIndNIO n)
  have hNIO : 2 ^ 18 ≤ keyIndNIO n := by unfold keyIndNIO; omega
  have hFit := KiWidthOfUnboundedSide.fits_of_ramWidthOK h.widthOK
    (v := 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n))
    (by
      have hw64 := h.hw64
      have : 1 * (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) ≤
          (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
        rw [Nat.one_mul]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega)
  unfold Fits at hFit
  have hw192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) h.hw192
  have hmul : 1024 * ((b.q_total + 1) * (2 ^ 18 + 1)) ≤
      1024 * ((b.q_total + 1) * (keyIndNIO n + 1)) :=
    Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left _ (by omega))
  omega

theorem KiShcrWidthHyps.bits_roCap_le_165 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : bits (keyIndCoreFuels S b).roCap ≤ 165 := by
  have hq := h.q_total_lt_two_pow_163
  have hlt : (keyIndCoreFuels S b).roCap < 2 ^ 165 := by
    dsimp only [keyIndCoreFuels]
    have h1 : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
    have h2 : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
    omega
  exact bits_le_of_lt_two_pow (by decide) hlt

theorem KiShcrWidthHyps.compLND_phase_le {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    16 * bits (keyIndCoreFuels S b).roCap + 80 ≤ 3000 := by
  have hb := h.bits_roCap_le_165
  omega

theorem KiShcrWidthHyps.fits_q_linear {S : Setup} {b : QueryBudget} {w n v : ℕ}
    (h : KiShcrWidthHyps S b w n) (hv : v ≤ 2 ^ 27 * (b.q_total + 1) + 2 ^ 35) :
    Fits w v := by
  have hT := pqxdhRAMTimeMin_ge S b b.q_ro (keyIndNIO n)
  have hNIO : 2 ^ 18 ≤ keyIndNIO n := by unfold keyIndNIO; omega
  have hmul : 1024 * ((b.q_total + 1) * (2 ^ 18 + 1)) ≤
      1024 * ((b.q_total + 1) * (keyIndNIO n + 1)) :=
    Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left _ (by omega))
  have hw64 := h.hw64
  refine KiWidthOfUnboundedSide.fits_of_ramWidthOK h.widthOK ?_
  have h1 : 64 * (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) ≤
      (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem KiShcrWidthHyps.fits_kiShcrNTop {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : Fits w (kiShcrNTop S b + 1) := by
  rcases h.clamped_or_w66 with hcl | hw66
  · have hon : b.q_on ≤ b.q_total := hcl.2
    have h1 : _root_.SignalPqxdh.activeSpkCount S b.q_on ≤ b.q_total :=
      le_trans (Nat.min_le_left _ _) hon
    have h2 : _root_.SignalPqxdh.activeSendCount S b.q_on ≤ b.q_total :=
      le_trans (Nat.min_le_left _ _) hon
    have hbase : kiShcrNBase S b ≤ b.q_total + 2 ^ 33 := by
      unfold kiShcrNBase; omega
    exact h.fits_q_linear (by unfold kiShcrNTop; omega)
  · obtain ⟨f1, f2, _, _, f5, f6⟩ := h.setup32
    have hspk : S.N_spk_tot ≤ 2 ^ 64 := by
      show S.N_id * S.N_recv ≤ 2 ^ 64
      exact le_trans (Nat.mul_le_mul f1 f2) (by decide)
    have hsend : S.N_send_tot ≤ 2 ^ 65 := by
      show S.N_id * S.N_send_opk + S.N_id * S.N_send_no_opk ≤ 2 ^ 65
      have ha : S.N_id * S.N_send_opk ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul f1 f5
      have hb : S.N_id * S.N_send_no_opk ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul f1 f6
      omega
    have h1 : _root_.SignalPqxdh.activeSpkCount S b.q_on ≤ 2 ^ 64 :=
      le_trans (Nat.min_le_right _ _) hspk
    have h2 : _root_.SignalPqxdh.activeSendCount S b.q_on ≤ 2 ^ 65 :=
      le_trans (Nat.min_le_right _ _) hsend
    have hpow65 : 2 ^ 65 ≤ 2 ^ (w - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hT := pqxdhRAMTimeMin_ge S b b.q_ro (keyIndNIO n)
    have hNIO : 2 ^ 18 ≤ keyIndNIO n := by unfold keyIndNIO; omega
    have hmul : 1024 * ((b.q_total + 1) * (2 ^ 18 + 1)) ≤
        1024 * ((b.q_total + 1) * (keyIndNIO n + 1)) :=
      Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left _ (by omega))
    have hTFit := KiWidthOfUnboundedSide.fits_of_ramWidthOK h.widthOK
      (v := 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n))
      (by
        have hw64 := h.hw64
        have : 1 * (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) ≤
            (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
          rw [Nat.one_mul]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega)
    unfold Fits at hTFit ⊢
    have h2w : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
      have hw1 : w = (w - 1) + 1 := by omega
      conv_rhs => rw [hw1, Nat.pow_succ]
      omega
    generalize 2 ^ (w - 1) = P at hpow65 h2w
    generalize 2 ^ w = Q at hTFit h2w ⊢
    unfold kiShcrNTop kiShcrNBase
    omega

theorem KiShcrWidthHyps.fits_dw3650_consts {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    Fits w (60000 * 3650 + 768 * w + 2048) ∧
    Fits w (opFitsK * w * (16 * (202 * 3650 + w + 4) + 1)) := by
  have hw64 := h.hw64
  have hw192 := h.hw192
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  refine ⟨?_, ?_⟩
  · unfold Fits; omega
  · unfold Fits opFitsK
    have : 16 * w * (16 * (202 * 3650 + w + 4) + 1) ≤
        16 * 192 * (16 * (202 * 3650 + 192 + 4) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) (by omega)
    omega

theorem KiShcrWidthHyps.widenRoom_dw3650 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    WidenRoom w (3650 * kiTightArgMul) ∧ WidenRoom w (keyIndAnsCap / 9) := by
  have hw50 : WidenRoom w (2 ^ 50) :=
    CanonKiTruncFitsW.widenRoom_mono_w (by decide) h.hw64 CanonAuthLeafOK.widenRoom_64_2pow50
  exact ⟨hw50.mono (by unfold kiTightArgMul; decide),
    hw50.mono (by unfold keyIndAnsCap; decide)⟩

theorem KiShcrWidthHyps.widenRoom_nIO {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    WidenRoom w (keyIndNIO n) := by
  have hw64 := h.hw64
  have hTge1024 : 1024 ≤ pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) := by
    have hT := pqxdhRAMTimeMin_ge S b b.q_ro (keyIndNIO n)
    have : 1 ≤ (b.q_total + 1) * (keyIndNIO n + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hT := pqxdhRAMTimeMin_ge S b b.q_ro (keyIndNIO n)
  have hTq : keyIndNIO n + 1 ≤ (b.q_total + 1) * (keyIndNIO n + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hNIO := KiWidthOfUnboundedSide.fits_of_ramWidthOK h.widthOK
    (v := opFitsK * w * (2 * ((keyIndNIO n + 31) / 32 + 1) + 1))
    (by
      unfold opFitsK
      have hdiv : (keyIndNIO n + 31) / 32 ≤ keyIndNIO n + 1 := by omega
      have h1 : 16 * w * (2 * ((keyIndNIO n + 31) / 32 + 1) + 1) ≤
          (32 * (keyIndNIO n + 1) + 48) * w := by nlinarith
      have h2 : (32 * (keyIndNIO n + 1) + 48) * w <
          (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
        nlinarith
      exact h1.trans_lt h2)
  have hBits := KiWidthOfUnboundedSide.fits_of_ramWidthOK h.widthOK
    (v := 9 * keyIndNIO n + 1)
    (by nlinarith)
  exact ⟨hNIO, hBits⟩

theorem compQFit_clampPhase1_pair {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (k1 k2 : ℕ+) {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [.prod (PB k1) (PB k2)] out) (x : Bytes × Bytes)
    (hc : compQFit A Q c (.cons (clampFixedVal (.prod (PB k1) (PB k2)) x) .nil)) :
    compQFit A Q (clampPhase1 c) (.cons x .nil) := by
  unfold clampPhase1
  have hn : needsClamp (.prod (PB k1) (PB k2)) = true := rfl
  simp only [hn, ↓reduceIte]
  refine ⟨trivial, fun x' hx' => ?_⟩
  rw [mem_gsupp_pure hx', clampFixedE_eval]
  refine (Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW.compQFit_rename A Q c renClamp1 _ _ (fun v => ?_)).mpr hc
  cases v with
  | zero => rfl
  | succ v' => nomatch v'

theorem compQFit_clampPhase3_pair {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (k1 k2 : ℕ+) {t₀ t₁ out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, .prod (PB k1) (PB k2)] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : Bytes × Bytes)
    (hc : compQFit A Q c
      (.cons v₀ (.cons v₁ (.cons (clampFixedVal (.prod (PB k1) (PB k2)) y) .nil)))) :
    compQFit A Q (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) := by
  unfold clampPhase3
  have hn : needsClamp (.prod (PB k1) (PB k2)) = true := rfl
  simp only [hn, ↓reduceIte]
  refine ⟨trivial, fun y' hy' => ?_⟩
  rw [mem_gsupp_pure hy', clampFixedE_eval]
  refine (Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhDW.compQFit_rename A Q c renClamp3 _ _ (fun v => ?_)).mpr hc
  cases v with
  | zero => rfl
  | succ v' => cases v' with
    | zero => rfl
    | succ v'' => cases v'' with
      | zero => rfl
      | succ v''' => nomatch v'''

private theorem exprFitsW_clampFixedPair {w B : ℕ} (hB : WidenRoom w B) (k1 k2 : ℕ+)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PB k1) (PB k2))) (ρ : Env Γ)
    (he : exprFitsW w sEnc e ρ) (h1 : (e.eval ρ).1.length ≤ B) (h2 : (e.eval ρ).2.length ≤ B) :
    exprFitsW w sEnc (clampFixedE (.prod (PB k1) (PB k2)) e) ρ ∧
      ValFitsW w sEnc (.prod (PB k1) (PB k2)) (clampFixedVal (.prod (PB k1) (PB k2)) (e.eval ρ)) := by
  refine ⟨⟨CanonKiTruncFitsW.exprFitsW_truncE hB (PB k1) (.fst e) ρ he h1,
      CanonKiTruncFitsW.exprFitsW_truncE hB (PB k2) (.snd e) ρ he h2⟩, ?_, ?_⟩
  · show Fits w (sEnc (S := pqAtomicSig) (.pbytes k1) ((e.eval ρ).1.take k1)).length
    rw [sEnc_pbytes_len]; exact lt_of_le_of_lt (by have := List.length_take_le' k1 (e.eval ρ).1; omega) hB.2
  · show Fits w (sEnc (S := pqAtomicSig) (.pbytes k2) ((e.eval ρ).2.take k2)).length
    rw [sEnc_pbytes_len]; exact lt_of_le_of_lt (by have := List.length_take_le' k2 (e.eval ρ).2; omega) hB.2

theorem compFitsW_clampPhase1_pair {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w B : ℕ} (hB : WidenRoom w B) (A : AnsPred I) (k1 k2 : ℕ+) {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [.prod (PB k1) (PB k2)] out) (x : Bytes × Bytes)
    (hx1 : x.1.length ≤ B) (hx2 : x.2.length ≤ B)
    (hc : compFitsW w sEnc A c (.cons (clampFixedVal (.prod (PB k1) (PB k2)) x) .nil)) :
    compFitsW w sEnc A (clampPhase1 c) (.cons x .nil) := by
  unfold clampPhase1
  have hn : needsClamp (.prod (PB k1) (PB k2)) = true := rfl
  simp only [hn, ↓reduceIte]
  obtain ⟨he, hv⟩ := exprFitsW_clampFixedPair hB k1 k2 (.var .zero) (.cons x .nil) trivial hx1 hx2
  refine ⟨he, fun x' hx' => ?_⟩
  rw [mem_gsupp_pure hx', clampFixedE_eval]
  exact ⟨hv, (Computational.Proofs.WordRAM.Compile.NatRangeCut.compFitsW_rename w sEnc A c renClamp1 _ _
    fun v => by cases v with | zero => rfl | succ v' => nomatch v').mpr hc⟩

theorem compFitsW_clampPhase3_pair {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w B : ℕ} (hB : WidenRoom w B) (A : AnsPred I) (k1 k2 : ℕ+)
    {t₀ t₁ out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I [t₀, t₁, .prod (PB k1) (PB k2)] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : Bytes × Bytes)
    (hy1 : y.1.length ≤ B) (hy2 : y.2.length ≤ B)
    (hc : compFitsW w sEnc A c
      (.cons v₀ (.cons v₁ (.cons (clampFixedVal (.prod (PB k1) (PB k2)) y) .nil)))) :
    compFitsW w sEnc A (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) := by
  unfold clampPhase3
  have hn : needsClamp (.prod (PB k1) (PB k2)) = true := rfl
  simp only [hn, ↓reduceIte]
  obtain ⟨he, hv⟩ := exprFitsW_clampFixedPair hB k1 k2 (.var (.succ (.succ .zero)))
    (.cons v₀ (.cons v₁ (.cons y .nil))) trivial hy1 hy2
  refine ⟨he, fun y' hy' => ?_⟩
  rw [mem_gsupp_pure hy', clampFixedE_eval]
  exact ⟨hv, (Computational.Proofs.WordRAM.Compile.NatRangeCut.compFitsW_rename w sEnc A c renClamp3 _ _
    fun v => by cases v with | zero => rfl | succ v' => cases v' with | zero => rfl | succ v'' => cases v'' with | zero => rfl | succ v''' => nomatch v''').mpr hc⟩

end PhaseSimpleOK

/-! ## 4. `ShcrCap`, `ShcrOutInv P ctCap`, `NoDhSecretsKeyInd`, and Serializer Bounds -/

/-- Exact width-indexed byte-length cap preserved across all 6 phases of `KeyInd.shcr` at
`nQ ≤ ramWireMax = 2 ^ 20` (`2 ^ 20 / 9 = 116508`). Dominated pointwise by `DWScale 3650`! -/
@[expose] def shcrWidthCap (m : ℕ) : ℕ :=
  if m = 32 then 116508
  else if m = 33 then 116509
  else if m = 64 then 233016
  else if m = 96 then 349524
  else if m = 128 then 466032
  else if m = 160 then 582540
  else if m = 192 then 699048
  else if m = 1568 then 116508
  else if m = 1569 then 116509
  else if m = 3168 then 116508
  else 3650 * m

theorem shcrWidthCap_le_dwScale3650 (m : ℕ) : shcrWidthCap m ≤ 3650 * m := by
  unfold shcrWidthCap; split_ifs <;> omega

/-- Per-leaf invariant bounding `.pbytes m` and `.bytes m` by `shcrWidthCap m`. -/
@[expose] def ShcrCap : (b : AtomicSort) → AtomicSort.den 0 Empty b → Prop
  | .pbytes m, x => x.length ≤ shcrWidthCap m
  | .bytes m, x => x.length ≤ shcrWidthCap m
  | _, _ => True

theorem leafAll_dwScale_of_shcrCap :
    ∀ (t : Ty pqAtomicSig) {v : t.denote},
      LeafAll ShcrCap t v → LeafAll (DWScale 3650) t v := by
  have hb : ∀ (b : AtomicSort) (v : AtomicSort.den 0 Empty b),
      ShcrCap b v → DWScale 3650 b v := by
    intro b v hv
    cases b with
    | pbytes m => exact le_trans hv (shcrWidthCap_le_dwScale3650 m)
    | bytes m => exact le_trans hv (shcrWidthCap_le_dwScale3650 m)
    | _ => trivial
  intro t
  induction t with
  | base b => intro v hv; exact hb b v hv
  | unit | bool | nat => intro _ _; trivial
  | opt t iht => intro v hv; cases v <;> [trivial; exact iht hv]
  | prod t u iht ihu => intro v hv; exact ⟨iht hv.1, ihu hv.2⟩
  | sum t u iht ihu => intro v hv; cases v <;> [exact iht hv; exact ihu hv]
  | list t iht => intro xs hxs x hx; exact iht (hxs x hx)
  | tbl t iht => intro f hf i; exact iht (hf i)

/-- Syntactic operator filter guaranteeing preservation of `ShcrCap`. -/
@[expose] def opShcrCapB : AtomicPureOp → Bool
  | .pbytesLit m bs | .bytesLit m bs => decide (bs.length ≤ shcrWidthCap m)
  | .pbytesCat m n | .bytesCat m n =>
    decide (shcrWidthCap m + shcrWidthCap n ≤ shcrWidthCap (m + n))
  | .pbytesCons _ m | .bytesCons _ m => decide (shcrWidthCap m + 1 ≤ shcrWidthCap (m + 1))
  | .pbytesWiden m d | .bytesWiden m d => decide (shcrWidthCap m ≤ shcrWidthCap (m + d))
  | .pbytesTakeK _ k | .bytesTakeK _ k => decide ((k : ℕ) ≤ shcrWidthCap k)
  | .pbytesTake _ | .bytesTake _ | .pbytesDrop _ | .bytesDrop _
  | .pbytesToBytes _ | .bytesToPbytes _ => true
  | .u32BeBytes | .u64LeBytes | .bv128ToBytes16 | .bv256ToBytes32
  | .bv512ToBytes64 | .bv256ToPbytes32 => true
  | .pbytesLen _ | .bytesLen _ | .pbytesEq _ _ | .bytesEq _ _ | .bytesLtOp _ _
  | .pu32Lit _ | .pu32OfNat | .pu32ToNat | .pu32Eq | .finVal _ | .finEq _
  | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _
  | .bytesToBv128 | .bytesToBv256 | .pbytesToBv256 | .bv128Xor | .u32ToNat | .u64ToNat => true
  | _ => false

theorem opLeaf_shcrCap : ∀ o : AtomicPureOp, opShcrCapB o = true →
    OpLeaf (O := pqAtomicOps) ShcrCap o := by
  intro o ho x hx
  cases o <;> simp only [opShcrCapB, decide_eq_true_eq, Bool.false_eq_true] at ho <;>
    dsimp only [pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, LeafAll, ShcrCap] at hx ⊢
  case pbytesLit _ _ | bytesLit _ _ => exact ho
  case pbytesCat _ _ | bytesCat _ _ => rw [List.length_append, PNat.add_coe]; have := hx.1; have := hx.2; omega
  case pbytesCons _ _ | bytesCons _ _ => rw [List.length_cons, PNat.add_coe, PNat.val_ofNat]; have : x.length ≤ shcrWidthCap _ := hx; omega
  case pbytesWiden _ _ | bytesWiden _ _ => rw [PNat.add_coe]; exact le_trans hx ho
  case pbytesTakeK _ _ | bytesTakeK _ _ => exact le_trans (List.length_take_le _ x) ho
  case pbytesTake _ | bytesTake _ => exact le_trans (List.length_take_le' x.1 x.2) hx.2
  case pbytesDrop _ | bytesDrop _ => rw [List.length_drop]; exact le_trans (Nat.sub_le _ _) hx.2
  case pbytesToBytes _ => simpa [CryptoVerification.E2E.ofU8] using hx
  case bytesToPbytes _ => simpa [CryptoVerification.E2E.toU8] using hx
  case u32BeBytes => rw [show (CryptoGames.HMAC.toBEBytes 4 x).length = 4 by simp [CryptoGames.HMAC.toBEBytes]]; decide
  case u64LeBytes => rw [show (_root_.ReductionDsl.toLEBytes 8 x).length = 8 by simp [_root_.ReductionDsl.toLEBytes]]; decide
  case bv128ToBytes16 => rw [show (_root_.ReductionDsl.toLEBytes 16 x).length = 16 by simp [_root_.ReductionDsl.toLEBytes]]; decide
  case bv256ToBytes32 => rw [show (CryptoGames.HMAC.keyToBytes32 x).length = 32 by simp [CryptoGames.HMAC.keyToBytes32]]; decide
  case bv512ToBytes64 => rw [CryptoVerification.LibsignalSpqrV1.coinBytes_length]; decide
  case bv256ToPbytes32 => rw [show (_root_.SignalPqxdh.word256ToBytes x).length = 32 by simp [_root_.SignalPqxdh.word256ToBytes]]; decide

theorem smpLeaf_shcrCap : SmpLeaf ShcrCap pqPrimIface := by
  intro s x _ y hy
  cases s with
  | bool | index _ => trivial
  | base b => cases b <;> trivial

theorem ansLeaf_shcrCap :
    AnsLeaf ShcrCap (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) := by
  intro pt x y hy
  have hbc := ansLeaf_byteCap_prim pt x y hy
  cases pt with
  | x25519 | x25519Base | pow8 | sigPkGen =>
    exact le_trans hbc (by decide : 14563 ≤ shcrWidthCap 32)
  | isCanonical | sigVerify _ => trivial
  | sigSign _ =>
    exact le_trans hbc (by decide : 14563 ≤ shcrWidthCap 64)
  | kemKeyGen =>
    exact ⟨le_trans hbc.1 (by decide : 14563 ≤ shcrWidthCap 1568),
      le_trans hbc.2 (by decide : 14563 ≤ shcrWidthCap 3168)⟩
  | kemEncaps =>
    rcases y with _ | ⟨ss, ct⟩
    · trivial
    · exact ⟨le_trans hbc.1 (by decide : 14563 ≤ shcrWidthCap 32),
        le_trans hbc.2 (by decide : 14563 ≤ shcrWidthCap 1568)⟩
  | kemDecaps =>
    rcases y with _ | ss
    · trivial
    · exact le_trans hbc (by decide : 14563 ≤ shcrWidthCap 32)
  | hkdfDerive96 _ =>
    exact ⟨le_trans hbc.1 (by decide : 14563 ≤ shcrWidthCap 32),
      le_trans hbc.2.1 (by decide : 14563 ≤ shcrWidthCap 32),
      le_trans hbc.2.2 (by decide : 14563 ≤ shcrWidthCap 32)⟩

theorem shcrCap_clampIn1 (x : Bytes × Bytes) :
    LeafAll ShcrCap (.prod (PB 1568) (PB 3168))
      (clampFixedVal (.prod (PB 1568) (PB 3168)) x) :=
  ⟨le_trans (List.length_take_le 1568 x.1) (by decide : 1568 ≤ shcrWidthCap 1568),
   le_trans (List.length_take_le 3168 x.2) (by decide : 3168 ≤ shcrWidthCap 3168)⟩

theorem shcrCap_clampIn2 (y : Bytes × Bytes) :
    LeafAll ShcrCap (.prod (PB 32) (PB 1568))
      (clampFixedVal (.prod (PB 32) (PB 1568)) y) :=
  ⟨le_trans (List.length_take_le 32 y.1) (by decide : 32 ≤ shcrWidthCap 32),
   le_trans (List.length_take_le 1568 y.2) (by decide : 1568 ≤ shcrWidthCap 1568)⟩

theorem shcrCap_keyIndQ {S : Setup} {nQ : ℕ} (hnQ : nQ ≤ ramWireMax) {q : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ q).length ≤ nQ) :
    LeafAll ShcrCap ((pqKeyIndCodec S).Q) ((pqKeyIndCodec S).qenc q) := by
  have hmax : nQ ≤ 2 ^ 20 := hnQ
  have h116 : nQ / 9 ≤ 116508 := by omega
  have hbnd : ∀ bu : _root_.SignalPqxdh.PreKeyBundleInput,
      (BitCodec.encode bu).length ≤ nQ →
      LeafAll ShcrCap (bundleT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.bundleV bu) := by
    intro bu hbu
    have hg := PqSigDdhQueryXTight.preKeyBundle_bytes_encode_len_ge bu
    have hopk : match bu.opkB? with
        | none => True
        | some (_, pk) => pk.length ≤ shcrWidthCap 32 := by
      rcases hop : bu.opkB? with _ | ⟨oid, pk⟩
      · trivial
      · have h1 : (BitCodec.encode (some (oid, pk))).length ≤ (BitCodec.encode bu).length := by
          change (BitCodec.encode (some (oid, pk))).length ≤
            (BitCodec.encode bu.ikB ++ BitCodec.encode bu.spkId ++ BitCodec.encode bu.spkB ++
              BitCodec.encode bu.spkSig ++ BitCodec.encode bu.opkB? ++ BitCodec.encode bu.pqspkId ++
              BitCodec.encode bu.pqspkB ++ BitCodec.encode bu.pqspkSig).length
          rw [hop]; simp only [List.length_append]; omega
        have h2 : 9 * pk.length + 1 ≤ (BitCodec.encode (some (oid, pk))).length := by
          change 9 * pk.length + 1 ≤ (true :: (BitCodec.encode oid ++ BitCodec.encode pk)).length
          simp only [List.length_cons, List.length_append, PqSigDdhQueryXTight.bytes_encode_length]
          omega
        show pk.length ≤ shcrWidthCap 32
        have : shcrWidthCap 32 = 116508 := rfl
        omega
    refine ⟨?_, trivial, ?_, ?_, ?_, trivial, ?_, ?_⟩
    · show bu.ikB.length ≤ shcrWidthCap 32; change bu.ikB.length ≤ 116508; omega
    · show bu.spkB.length ≤ shcrWidthCap 32; change bu.spkB.length ≤ 116508; omega
    · show bu.spkSig.length ≤ shcrWidthCap 64; change bu.spkSig.length ≤ 233016; omega
    · rcases hop : bu.opkB? with _ | ⟨oid, pk⟩
      · simp only [_root_.ReductionDsl.bundleV, hop, LeafAll]
      · rw [hop] at hopk
        simp only [_root_.ReductionDsl.bundleV, hop, LeafAll]
        exact ⟨trivial, hopk⟩
    · show bu.pqspkB.length ≤ shcrWidthCap 1568; change bu.pqspkB.length ≤ 116508; omega
    · show bu.pqspkSig.length ≤ shcrWidthCap 64; change bu.pqspkSig.length ≤ 233016; omega
  have hhdr : ∀ hd : _root_.SignalPqxdh.HandshakeHdr,
      (BitCodec.encode hd).length ≤ nQ →
      LeafAll ShcrCap (hdrT (ℓ := 0) (Pt := Empty)) (_root_.ReductionDsl.hdrV hd) ∧
        hd.kemCt.length ≤ nQ / 9 := by
    intro hd hhd
    have hg : 9 * (hd.ikAPk.length + hd.ekAPk.length + hd.kemCt.length) + 3 ≤
        (BitCodec.encode hd).length := by
      change _ ≤ (BitCodec.encode hd.ikAPk ++ BitCodec.encode hd.ekAPk ++
        BitCodec.encode hd.spkId ++ BitCodec.encode hd.opkId? ++ BitCodec.encode hd.pqspkId ++
        BitCodec.encode hd.kemCt).length
      simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length]
      omega
    refine ⟨⟨?_, ?_, trivial, ?_, trivial, ?_⟩, by omega⟩
    · show hd.ikAPk.length ≤ shcrWidthCap 32; change hd.ikAPk.length ≤ 116508; omega
    · show hd.ekAPk.length ≤ shcrWidthCap 32; change hd.ekAPk.length ≤ 116508; omega
    · show LeafAll (S := pqAtomicSig) ShcrCap (.opt (.base .pu32)) hd.opkId?
      cases hd.opkId? <;> trivial
    · show hd.kemCt.length ≤ shcrWidthCap 1568; change hd.kemCt.length ≤ 116508; omega
  cases q with
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | revealDhSecrets | revealSpkSk _ _ =>
    trivial
  | testSession s | revealSessionKey s =>
    cases s <;> trivial
  | initiateOPK u i bu =>
    have hbu : (BitCodec.encode bu).length ≤ nQ := by
      have : (BitCodec.encode bu).length ≤ ((keyIndGame S).encQ (.initiateOPK u i bu)).length := by
        change (BitCodec.encode bu).length ≤ (BitCodec.encode (4 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode i ++ BitCodec.encode bu).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, hbnd bu hbu⟩
  | initiateNoOPK u i bu =>
    have hbu : (BitCodec.encode bu).length ≤ nQ := by
      have : (BitCodec.encode bu).length ≤ ((keyIndGame S).encQ (.initiateNoOPK u i bu)).length := by
        change (BitCodec.encode bu).length ≤ (BitCodec.encode (5 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode i ++ BitCodec.encode bu).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, hbnd bu hbu⟩
  | acceptOPK u j o hd =>
    have hhd : (BitCodec.encode hd).length ≤ nQ := by
      have : (BitCodec.encode hd).length ≤ ((keyIndGame S).encQ (.acceptOPK u j o hd)).length := by
        change (BitCodec.encode hd).length ≤ (BitCodec.encode (6 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode j ++ BitCodec.encode o ++ BitCodec.encode hd).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, trivial, (hhdr hd hhd).1⟩
  | acceptNoOPK u j k hd =>
    have hhd : (BitCodec.encode hd).length ≤ nQ := by
      have : (BitCodec.encode hd).length ≤ ((keyIndGame S).encQ (.acceptNoOPK u j k hd)).length := by
        change (BitCodec.encode hd).length ≤ (BitCodec.encode (7 : ℕ) ++ BitCodec.encode u ++
          BitCodec.encode j ++ BitCodec.encode k ++ BitCodec.encode hd).length
        simp only [List.length_append]; omega
      omega
    exact ⟨trivial, trivial, trivial, (hhdr hd hhd).1⟩
  | roQuery sec =>
    have hs := PqSigDdhQueryXTight.keyIndGame_roQuery_len_le hq
    show sec.length ≤ shcrWidthCap 192
    change sec.length ≤ 699048; omega
  | registerKey sk =>
    have hs := PqSigDdhQueryXTight.keyIndGame_registerKey_len_le hq
    show sk.length ≤ shcrWidthCap 32
    change sk.length ≤ 116508; omega

/-! ### 4b. `compOpsB opShcrCapB = true` Across All 6 Phases of `shcrKeyInd1KeyKindAtomicProgH` -/

section ShcrCapOps

@[expose] def legacyScB : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op → Bool
  | .inl (.lit m bs) => decide (bs.length ≤ shcrWidthCap m)
  | .inl (.cat m n) => decide (shcrWidthCap m + shcrWidthCap n ≤ shcrWidthCap (m + n))
  | .inl (.cons _ m) => decide (shcrWidthCap m + 1 ≤ shcrWidthCap (m + 1))
  | .inl (.widen m d) => decide (shcrWidthCap m ≤ shcrWidthCap (m + d))
  | .inl (.takeK _ k) => decide ((k : ℕ) ≤ shcrWidthCap k)
  | .inl (.take _) | .inl (.drop _) | .inl (.len _) | .inl (.eq _ _) => true
  | .inl .varint => false
  | .inr (.lit _) | .inr .ofNat | .inr .toNat | .inr .eq => true

private theorem exprOpsB_mapOpExpr_sc (o : _root_.SignalPqxdh.LegacyCosted.pqxdhOps.Op)
    {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqxdhOps.dom o))) :
    exprOpsB opShcrCapB (mapOpExpr o a) = (legacyScB o && exprOpsB opShcrCapB a) := by
  rcases o with o | o <;> cases o <;> rfl

private theorem exprOpsB_mapExpr_sc {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) :
    exprOpsB opShcrCapB (mapExpr e) = exprOpsB legacyScB e := by
  induction e <;> simp [mapExpr, exprOpsB, exprOpsB_mapOpExpr_sc, *]

private theorem shcrKH_sc_all (S : Setup) (b : QueryBudget) :
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).init = true ∧
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).chDone = true ∧
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).finish = true ∧
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).resume = true ∧
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true ∧
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true :=
  shcrKH_opsB_all S b
    (compOpsB_mapComp_tlPrimKeyInd_gen (fun e => exprOpsB_mapExpr_sc e)
      (fun s _ => by cases s <;> rfl)
      (fun g e he => by cases g <;> first | exact he | rfl))
    (fun _ hs => by simp only [shcrRoListAtomicE, exprOpsB, exprOpsB_rename, hs, Bool.true_and]; rfl)
    (fun _ {_ _ _ _} h1 h2 h3 => compOpsB_bind (by show (exprOpsB (O := pqAtomicOps) opShcrCapB _ && (exprOpsB (O := pqAtomicOps) opShcrCapB _ && (exprOpsB (O := pqAtomicOps) opShcrCapB _ && (true && exprOpsB (O := pqAtomicOps) opShcrCapB _)))) = true; rw [h1, h2, h3]; rfl) (by as_aux_lemma => kernel_rfl))
    (fun _ => rfl)
    (by simp only [shcrKeyInd1KeyKindAtomicProgH, shcr1KeyKindInitC, shcr1KeyKindBaseInit]; split <;> as_aux_lemma => kernel_rfl)
    (by kernel_rfl) (by kernel_rfl)
    ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl,
     fun opk => by cases opk <;> as_aux_lemma => kernel_rfl⟩

theorem shcrKH_sc_init (S : Setup) (b : QueryBudget) :
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).init = true := (shcrKH_sc_all S b).1
theorem shcrKH_sc_chDone (S : Setup) (b : QueryBudget) :
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).chDone = true := (shcrKH_sc_all S b).2.1
theorem shcrKH_sc_finish (S : Setup) (b : QueryBudget) :
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).finish = true := (shcrKH_sc_all S b).2.2.1
theorem shcrKH_sc_resume (S : Setup) (b : QueryBudget) :
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).resume = true := (shcrKH_sc_all S b).2.2.2.1
theorem shcrKH_sc_handlePost (S : Setup) (b : QueryBudget) :
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).handlePost = true := (shcrKH_sc_all S b).2.2.2.2.1
theorem shcrKH_sc_handlePre (S : Setup) (b : QueryBudget) :
    compOpsB opShcrCapB (shcrKeyInd1KeyKindAtomicProgH S b).handlePre = true := (shcrKH_sc_all S b).2.2.2.2.2

end ShcrCapOps

/-! ### 4c. Unconditional `NoDhSecretsKeyInd` & Native Output Serializer Bounds -/

section NoDhAndSer

open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (compNoDhB_sound containsDhSecretsB
  envAvoidsDh_of_all)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (flatSer_time_bits_noNat_le
  noDhSecretsKeyInd_of_avoidsDh regLen_ge13)

private theorem smp_prim_noDh :
    ∀ s, containsDhSecretsB (pqPrimIface.smp.sTy s) = false := by
  intro s; cases s <;> rfl

private theorem cod_prim_noDh :
    ∀ g, containsDhSecretsB (pqPrimIface.cod g) = false := by
  intro g; cases g <;> rfl

private theorem envAvoidsDh_cons2 {t₁ t₂ : Ty pqAtomicSig}
    (h₁ : containsDhSecretsB t₁ = false) (h₂ : containsDhSecretsB t₂ = false)
    (v₁ : t₁.denote) (v₂ : t₂.denote) :
    Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.EnvAvoidsDh (.cons v₁ (.cons v₂ .nil)) :=
  envAvoidsDh_of_all (fun _ ht => by rcases List.mem_cons.1 ht with rfl | ht; exact h₁; rcases List.mem_cons.1 ht with rfl | ht; exact h₂; nomatch ht) _

theorem kiShcr_noDh_pre (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    {r : ((pqKeyIndCodec S).R).denote} {s' : shcrKindStTy.denote}
    (hv : Sum.inl (r, s') ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (wireEval (canonKiShcrHR2 S b w hw0).handlePre (.cons s (.cons q .nil)))) :
    NoDhSecretsKeyInd r :=
  noDhSecretsKeyInd_of_avoidsDh r (compNoDhB_sound smp_prim_noDh cod_prim_noDh
    (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
    (shcrKeyInd1KeyKindAtomicProgH S b).handlePre _ (envAvoidsDh_cons2 rfl rfl s q)
    (PqTagCapLeavesClosed.shcrKH_noDh_handlePre S b) _
    (gsupp_canonKiPrim_subset hw0 keyIndAnsCap (shcrKeyInd1KeyKindAtomicProgH S b).handlePre
      (shcrKH_toAuth_inRange S b).handlePre (.cons s (.cons q .nil)) hv)).2.1

set_option linter.constructorNameAsVariable false in
theorem kiShcr_noDh_res (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote}
    (y : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      NoDhSecretsKeyInd v.1 :=
  ball_of_bex_heq rfl rfl (P₂ := fun v : (((pqKeyIndCodec S).R).prod shcrKindStTy).denote =>
      NoDhSecretsKeyInd v.1) HEq.rfl HEq.rfl
    (gsupp_canonKiShcrHR2_resume_bex S b hw0 s pv y) fun v hv0 =>
    noDhSecretsKeyInd_of_avoidsDh v.1 (compNoDhB_sound smp_prim_noDh cod_prim_noDh
      (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) (shcr1KeyKindResumeCH S b) _
      (envAvoidsDh_of_all (fun _ ht => by
        rcases List.mem_cons.1 ht with rfl | ht; rfl; rcases List.mem_cons.1 ht with rfl | ht; rfl
        rcases List.mem_cons.1 ht with rfl | ht; rfl; nomatch ht) _)
      (PqTagCapLeavesClosed.shcrKH_noDh_resume S b) v hv0).2.1

theorem kiShcr_noDh_post (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    {v : (((pqKeyIndCodec S).R).prod shcrKindStTy).denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (wireEval (canonKiShcrHR2 S b w hw0).handlePost (.cons s (.cons q .nil)))) :
    NoDhSecretsKeyInd v.1 :=
  noDhSecretsKeyInd_of_avoidsDh v.1 (compNoDhB_sound smp_prim_noDh cod_prim_noDh
    (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
    (shcrKeyInd1KeyKindAtomicProgH S b).handlePost _ (envAvoidsDh_cons2 rfl rfl s q)
    (PqTagCapLeavesClosed.shcrKH_noDh_handlePost S b) v
    (gsupp_canonKiPrim_subset hw0 keyIndAnsCap (shcrKeyInd1KeyKindAtomicProgH S b).handlePost
      (shcrKH_toAuth_inRange S b).handlePost (.cons s (.cons q .nil)) hv)).2.1

/-- Sort-indexed response byte cap: `1568`-width KEM public keys/ciphertexts fit `max 1568 B`,
and all other byte/pbytes fields fit `B`. -/
@[expose] def RespLeaf (B : ℕ) : (b : AtomicSort) → AtomicSort.den 0 Empty b → Prop
  | .pbytes m, x => if m.val = 1568 then x.length ≤ max 1568 B else x.length ≤ B
  | .bytes m, x => if m.val = 1568 then x.length ≤ max 1568 B else x.length ≤ B
  | _, _ => True

theorem pbSer_time_le_any (w : ℕ) (k : ℕ+) {π : List Bool} (hπ : π.length ≤ 1) (x : Bytes) :
    (pbSer w k π).time x ≤ 24 * (9 * x.length + 2) + 46 := by
  have hf := flatSer_time_bits_noNat_le (S := pqAtomicSig) (w := w) regLen_ge13 (PB k)
    trivial trivial π x
  have hb : (Computational.Proofs.WordRAM.Native.PqQuerySer.flatSer regLen_ge13 (PB k) trivial π).bits x =
      BitCodec.encode x := pbSer_bits w k π x
  change (pbSer w k π).time x ≤ _ at hf
  rw [hb, Computational.Proofs.WordRAM.Form1.PqPrimAnsBound.bytes_encode_length] at hf
  dsimp only [Computational.Proofs.WordRAM.DslBitCodecProofs.tyNodes] at hf
  omega

private theorem uint32_encode_len (u : UInt32) : (BitCodec.encode u).length = 32 := by
  change ((List.ofFn (fun i : Fin 32 => u.toBitVec.getLsbD i.val))).length = 32
  simp

private theorem encode_nat_idx_le_10 {idx : ℕ} (h : idx ≤ 10) :
    (BitCodec.encode idx).length ≤ 12 := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_nat_len_le idx
  have h2 : Nat.log 2 (idx + 1) < 4 :=
    Nat.log_lt_of_lt_pow (by omega) (by omega : idx + 1 < 2 ^ 4)
  omega

private theorem encode_opt_u32_none_len : (BitCodec.encode (none : Option UInt32)).length = 1 := rfl

private theorem encode_opt_pair_none_len :
    (BitCodec.encode (none : Option (UInt32 × Bytes))).length = 1 := rfl

theorem keyIndRdec_encode_len_le_of_respLeaf {B : ℕ} {S : Setup} (t : KeyIndQuery S)
    {r : ((pqKeyIndCodec S).R).denote} (hno : NoDhSecretsKeyInd r)
    (hB : LeafAll (RespLeaf B) ((pqKeyIndCodec S).R) r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤
      54 * B + 18 * max 1568 B + 200 := by
  have hBmax : B ≤ max 1568 B := le_max_right 1568 B
  have hdrLen : ∀ h : (hdrT (ℓ := 0) (Pt := Empty)).denote,
      LeafAll (RespLeaf B) (hdrT (ℓ := 0) (Pt := Empty)) h →
      (BitCodec.encode (_root_.ReductionDsl.hdrOfV (ℓ := 0) (Pt := Empty) h)).length ≤
        18 * B + 9 * max 1568 B + 110 := by
    intro ⟨(ik : Bytes), (ek : Bytes), (spkId : UInt32), (opk? : Option UInt32), (kId : UInt32), (kCt : Bytes)⟩ hh
    have hik : ik.length ≤ B := hh.1; have hek : ek.length ≤ B := hh.2.1
    have hct : kCt.length ≤ max 1568 B := hh.2.2.2.2.2
    have hop : (BitCodec.encode opk?).length ≤ 33 := by
      cases opk? with
      | none => rw [encode_opt_u32_none_len]; omega
      | some o => change (true :: BitCodec.encode o).length ≤ 33; rw [List.length_cons, uint32_encode_len]
    change (BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode spkId ++
      BitCodec.encode opk? ++ BitCodec.encode kId ++ BitCodec.encode kCt).length ≤ _
    simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length, uint32_encode_len]; omega
  have dkLen : ∀ dk : (drKeyT (ℓ := 0) (Pt := Empty)).denote,
      LeafAll (RespLeaf B) (drKeyT (ℓ := 0) (Pt := Empty)) dk →
      (BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)).length ≤ 27 * B + 10 := by
    intro ⟨(rk : Bytes), (ck : Bytes), (pk : Bytes)⟩ hd
    have h1 : rk.length ≤ B := hd.1; have h2 : ck.length ≤ B := hd.2.1; have h3 : pk.length ≤ B := hd.2.2
    change (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pk).length ≤ _
    simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length]; omega
  rcases r with ⟨⟩ | ⟨a : Bytes, b : Bytes⟩ | (pk : Bytes) | ⟨a : Bytes, b : Bytes⟩ |
    ⟨ikB : Bytes, spkId : UInt32, spkB : Bytes, spkSig : Bytes, opkB? : Option (UInt32 × Bytes),
      pqspkId : UInt32, pqspkB : Bytes, pqspkSig : Bytes⟩ |
    hdr | ⟨dk, hdr⟩ | ⟨⟩ | dk | dh | (sk : Bytes)
  · have := encode_nat_idx_le_10 (idx := 0) (by decide); change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · have : a.length ≤ B := hB.1; have : b.length ≤ B := hB.2
    have := encode_nat_idx_le_10 (idx := 1) (by decide)
    change ((BitCodec.encode (1 : ℕ) ++ BitCodec.encode a) ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length]; omega
  · have : pk.length ≤ B := hB; have := encode_nat_idx_le_10 (idx := 2) (by decide)
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ _
    simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length]; omega
  · have : a.length ≤ B := hB.1; have : b.length ≤ B := hB.2
    have := encode_nat_idx_le_10 (idx := 3) (by decide)
    change ((BitCodec.encode (3 : ℕ) ++ BitCodec.encode a) ++ BitCodec.encode b).length ≤ _
    simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length]; omega
  · have : ikB.length ≤ B := hB.1; have : spkB.length ≤ B := hB.2.2.1; have : spkSig.length ≤ B := hB.2.2.2.1
    have : pqspkB.length ≤ max 1568 B := hB.2.2.2.2.2.2.1; have : pqspkSig.length ≤ B := hB.2.2.2.2.2.2.2
    have h4 : (BitCodec.encode opkB?).length ≤ 9 * B + 35 := by
      rcases opkB? with _ | ⟨oid, opk⟩
      · rw [encode_opt_pair_none_len]; omega
      · have : opk.length ≤ B := hB.2.2.2.2.1.2
        change (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length ≤ _
        simp only [List.length_cons, List.length_append, uint32_encode_len, PqSigDdhQueryXTight.bytes_encode_length]; omega
    have := encode_nat_idx_le_10 (idx := 4) (by decide)
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ikB ++ BitCodec.encode spkId ++
      BitCodec.encode spkB ++ BitCodec.encode spkSig ++ BitCodec.encode opkB? ++
      BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig)).length ≤ _
    simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length, uint32_encode_len]; omega
  · have := hdrLen hdr hB; have := encode_nat_idx_le_10 (idx := 5) (by decide)
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (_root_.ReductionDsl.hdrOfV (ℓ := 0) (Pt := Empty) hdr)).length ≤ _
    rw [List.length_append]; omega
  · have := dkLen dk hB.1; have := hdrLen hdr hB.2; have := encode_nat_idx_le_10 (idx := 6) (by decide)
    change ((BitCodec.encode (6 : ℕ) ++ BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)) ++
      BitCodec.encode (_root_.ReductionDsl.hdrOfV (ℓ := 0) (Pt := Empty) hdr)).length ≤ _
    simp only [List.length_append]; omega
  · have := encode_nat_idx_le_10 (idx := 7) (by decide); change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · have := dkLen dk hB; have := encode_nat_idx_le_10 (idx := 8) (by decide)
    change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode (_root_.ReductionDsl.drKeyOfV (ℓ := 0) (Pt := Empty) dk)).length ≤ _
    rw [List.length_append]; omega
  · exact hno.elim
  · have : sk.length ≤ B := hB; have := encode_nat_idx_le_10 (idx := 10) (by decide)
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ _
    simp only [List.length_append, PqSigDdhQueryXTight.bytes_encode_length]; omega

theorem keyIndRdec_honest_encode_len_le {S : Setup} {n : ℕ} (hn : ramWireMin ≤ n)
    (t : KeyIndQuery S) {r : ((pqKeyIndCodec S).R).denote}
    (hno : NoDhSecretsKeyInd r)
    (hB : LeafAll (RespLeaf 64) ((pqKeyIndCodec S).R) r) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ n := by
  have hl := keyIndRdec_encode_len_le_of_respLeaf t hno hB
  have hm : max 1568 64 = 1568 := by decide
  have hmin : 54 * 64 + 18 * 1568 + 200 ≤ ramWireMin := by unfold ramWireMin; decide
  rw [hm] at hl
  omega

end NoDhAndSer

/-! ## 5. Static Cost `Fits w` & Master Per-Phase `compFitsW` + `ShcrCap` + `LNLe` Closers -/

section PhaseFitsWAndReach

open Computational.Proofs.SignalPqxdh.AtomicLift (compRename_cost exprRename_cost finSidToNatExpr
  mapComp_cost_eleven_mul_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE keyIndSentinel
   keyIndSentinel_le shcrActiveGenSpkLeg shcrChDoneLeg shcrCorruptLeg shcrExtractLeg shcrGenOpkLeg
   shcrGetRoE shcrInitMidTy shcrAccMidTy shcrInitPrin1KeyLeg shcrRegKeyLeg shcrResumePreRoC
   shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrSetRoRespC shcrTestLeg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
  (roShadowQueryC_cost_le shcrActiveGenSpkLeg_cost_le shcrKindChDoneC_cost_le
   shcrKindFinishC_cost_le shcrResumePreRoC_cost_le shcrRoArmK_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKHCost
  (shcrAcceptPostRoCH_cost_le shcrAcceptPreRoCH_cost_le shcrInitiatePostRoCH_cost_le
   shcrInitiatePreRoCH_cost_le shcrResumePostRoCH_cost_le tryPauseHC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop avlEmptyE
  dfltB192E dfltDrKeyE)

private theorem setupFits32_log2_N_dh_le {S : Setup} (hS : SetupFits32 S) :
    Nat.log 2 S.N_dh ≤ 97 := by
  rcases Nat.eq_zero_or_pos S.N_dh with h0 | hpos
  · rw [h0]; decide
  · obtain ⟨f1, f2, f3, _, f5, f6⟩ := hS
    have hlt : S.N_dh < 2 ^ 97 := by
      unfold Setup.N_dh Setup.N_opk_tot Setup.N_spk_tot Setup.N_send_tot
        Setup.N_send_opk_tot Setup.N_send_no_opk_tot
      have c12 : (2 : ℕ) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      have c123 : (2 : ℕ) ^ 64 * 2 ^ 32 = 2 ^ 96 := by decide
      have h12 : S.N_id * S.N_recv ≤ 2 ^ 64 := c12 ▸ Nat.mul_le_mul f1 f2
      have h123 : S.N_id * S.N_recv * S.N_opk ≤ 2 ^ 96 := c123 ▸ Nat.mul_le_mul h12 f3
      have h15 : S.N_id * S.N_send_opk ≤ 2 ^ 64 := c12 ▸ Nat.mul_le_mul f1 f5
      have h16 : S.N_id * S.N_send_no_opk ≤ 2 ^ 64 := c12 ▸ Nat.mul_le_mul f1 f6
      omega
    exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (b := 2) (Nat.ne_of_gt hpos) hlt)

private theorem shcr1KeyKindInitC_fitsW {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    Fits w (shcr1KeyKindInitC S b).cost := by
  have hlog := setupFits32_log2_N_dh_le h.setup32
  have hSent : bits (keyIndSentinel S b) ≤ b.q_total + 2 := by
    have h1 := _root_.ReductionDsl.bits_mono (keyIndSentinel_le S b)
    have h2 := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_le_add_one (b.q_total + 1)
    omega
  have hSpk : bits (_root_.SignalPqxdh.activeSpkCount S b.q_on) ≤ Nat.log 2 S.N_dh + 1 := by
    have h1 := _root_.ReductionDsl.bits_mono
      (show _root_.SignalPqxdh.activeSpkCount S b.q_on ≤ S.N_dh by
        unfold _root_.SignalPqxdh.activeSpkCount Setup.N_dh; omega)
    rw [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_eq_log2_succ] at h1
    exact h1
  have hSend : bits (_root_.SignalPqxdh.activeSendCount S b.q_on) ≤ Nat.log 2 S.N_dh + 1 := by
    have h1 := _root_.ReductionDsl.bits_mono
      (show _root_.SignalPqxdh.activeSendCount S b.q_on ≤ S.N_dh by
        unfold _root_.SignalPqxdh.activeSendCount Setup.N_dh; omega)
    rw [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_eq_log2_succ] at h1
    exact h1
  have hBase : (shcr1KeyKindBaseInit S b).cost ≤ 60 + 2 * Nat.log 2 S.N_dh + b.q_total := by
    dsimp only [shcr1KeyKindBaseInit]
    split
    · simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptyStE,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.scMk,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.cost_sBool,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.cost_v, Comp.cost, Expr.cost,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_0]
      omega
    · simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptyStE,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.scMk,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.cost_sIndex,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.cost_sBool,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.cost_v, Comp.cost, Expr.cost,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bits_0]
      omega
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd (shcr1KeyKindBaseInit S b)
  have hAvl : (emptyRoAvlE (Γ := [.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy),
      .prod (PB 1568) (PB 3168)])).cost ≤ 320 := by
    decide
  refine h.fits_q_linear ?_
  simp only [shcr1KeyKindInitC, Comp.cost, Expr.cost] at hAvl ⊢
  omega

private theorem shcrKindChDoneC_fitsW {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : Fits w shcrKindChDoneC.cost :=
  h.fits_q_linear (le_trans shcrKindChDoneC_cost_le (by omega))

private theorem shcrKindFinishC_fitsW {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    Fits w (shcrKindFinishC (keyIndCoreFuels S b).M_on).cost := by
  have hm : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have hc := shcrKindFinishC_cost_le (keyIndCoreFuels S b).M_on
  exact h.fits_q_linear (by omega)

private theorem runAt2_cost' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : Comp pqAtomicOps I [A, B] R) :
    (runAt2 aE bE c).cost = c.cost + aE.cost + bE.cost + 4 := by
  simp only [runAt2, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem runAt3_cost' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps I [A, B, C] R) :
    (runAt3 aE bE cE m).cost = m.cost + aE.cost + bE.cost + cE.cost + 6 := by
  simp only [runAt3, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem runAt4_cost' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (m : Comp pqAtomicOps I [A, B, C, D] R) :
    (runAt4 aE bE cE dE m).cost = m.cost + aE.cost + bE.cost + cE.cost + dE.cost + 8 := by
  simp only [runAt4, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem runAt5_cost' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E)
    (m : Comp pqAtomicOps I [A, B, C, D, E] R) :
    (runAt5 aE bE cE dE eE m).cost =
      m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + 10 := by
  simp only [runAt5, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem runAt6_cost' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B C D E F R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (fE : Expr pqAtomicOps Γ F)
    (m : Comp pqAtomicOps I [A, B, C, D, E, F] R) :
    (runAt6 aE bE cE dE eE fE m).cost =
      m.cost + aE.cost + bE.cost + cE.cost + dE.cost + eE.cost + fE.cost + 12 := by
  simp only [runAt6, Comp.cost, exprRename_cost, compRename_cost]; omega

private theorem shcrRoListAtomicE_cost_le' {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy)) :
    (shcrRoListAtomicE sE).cost ≤ sE.cost + 20 := by
  simp only [shcrRoListAtomicE, shcrGetRoE,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stRo,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.scBase,
    exprRename_cost, mapExpr, Expr.cost]; omega

private theorem shcrKindResumeCH_cost_le'' (S : Setup) (K_on capRo : ℕ) :
    (shcrKindResumeCH S K_on capRo).cost ≤
      38000 + 2000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7950 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrResumePreRoC_cost_le
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd shcrResumePreRoC
  have hPost := shcrResumePostRoCH_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrResumePostRoCH S K_on)
  let G0 := embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
      (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) ::
    shcrKindStTy ::
    embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy ::
    .prod (PB 32) (PB 1568) :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0)
    (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v1)
  simp only [shcrKindResumeCH, runAt3_cost', runAt6_cost', Comp.cost, Expr.cost, Expr.v0, Expr.v1,
    Expr.v2, Expr.v3, Expr.v4] at hRo hRoList ⊢
  omega

private theorem shcr1KeyKindResumeCH_fitsW {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) : Fits w (shcr1KeyKindResumeCH S b).cost := by
  have hm : (keyIndCoreFuels S b).M_on ≤ b.q_total := Nat.min_le_right _ _
  have hd : min (keyIndCoreFuels S b).M_on S.N_dh ≤ b.q_total := le_trans (Nat.min_le_left _ _) hm
  have hs : min (keyIndCoreFuels S b).M_on S.N_sess_tot ≤ b.q_total :=
    le_trans (Nat.min_le_left _ _) hm
  have hb := h.bits_roCap_le_165
  have hc := shcrKindResumeCH_cost_le'' S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap
  exact h.fits_q_linear (le_trans hc (by omega))

private theorem shcrInitArmPostKH_cost_le'' (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPostKH S K_on capRo N_s opk).cost ≤
      37500 + 4000 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 7950 * K_on +
        (4420 * bits capRo + 1400) := by
  have hPre := shcrInitiatePreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrInitiatePreRoCH S K_on opk)
  have hPost := shcrInitiatePostRoCH_cost_le S K_on
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrInitiatePostRoCH S K_on)
  let G0 := embedTy shcrInitMidTy ::
    embedTy (.sum _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS shcrInitMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0)
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v3)
  simp only [shcrInitArmPostKH, initPayToNatE, aop, runAt2_cost', runAt4_cost', Comp.cost,
    Expr.cost, Expr.v0, Expr.v1, Expr.v3, Expr.v4, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost] at hRo hRoList ⊢
  omega

private theorem shcrInitArmPreKH_cost_le'' (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool) :
    (shcrInitArmPreKH S K_on capRo N_s opk).cost ≤
      46300 + 5750 * min K_on S.N_dh + 15400 * min K_on S.N_sess_tot + 9200 * K_on +
        (4420 * bits capRo + 1400) := by
  let tp := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.tryPauseHC
    S K_on opk
    (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
    (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy])
    (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy,
           _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initQTy]) .zero .zero
  have hTp : tp.cost ≤ 3902 + 556 * min K_on S.N_dh + 321 * K_on := tryPauseHC_cost_le S K_on opk
  have hTpMap := mapComp_cost_eleven_mul_le tlPrimKeyInd tp
  have hPost := shcrInitArmPostKH_cost_le'' S K_on capRo N_s opk
  dsimp only [tp] at hTp hTpMap
  simp only [shcrInitArmPreKH, initPayToNatE, aop, runAt2_cost', compRename_cost, Comp.cost,
    Expr.cost, Expr.v0, Expr.v1, Expr.v3, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
    AtomicPureOp.cost]
  omega

private theorem shcrAccArmPostKH_cost_le'' (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool) :
    (shcrAccArmPostKH S K_on capRo N_o opk).cost ≤
      56100 + 16700 * min K_on S.N_dh + 960 * K_on + (4420 * bits capRo + 1400) := by
  have hPre := shcrAcceptPreRoCH_cost_le S K_on opk
  have hPreMap := mapComp_cost_eleven_mul_le tlPrimKeyInd
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrAcceptPreRoCH S K_on opk)
  have hPost := shcrAcceptPostRoCH_cost_le S K_on opk
  have hPostMap := mapComp_cost_eleven_mul_le tlPrimKeyInd
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrAcceptPostRoCH S K_on opk)
  let G0 := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id))
      (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_cost_le tlPrimKeyInd capRo (Γ := G0)
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRoList := shcrRoListAtomicE_cost_le' (Γ := G0) (.fst .v3)
  simp only [shcrAccArmPostKH, accPayToNatE, atomicRNoneE, aop, runAt2_cost', runAt5_cost',
    Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost] at hRo hRoList ⊢
  omega

private theorem shcrLiftLegArmK_cost_le'' (S : Setup) (K_on : ℕ) {A : Ty pqAtomicSig}
    {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqPrimIface
      [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, P]
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.SCS)
    (hPay : payE.cost ≤ 40) (hLeg : leg.cost ≤ 8900 + 350 * K_on) :
    (shcrLiftLegArmK S payE leg).cost ≤ 19000 + 750 * K_on := by
  have hMap := mapComp_cost_eleven_mul_le tlPrimKeyInd leg
  simp only [shcrLiftLegArmK, runAt2_cost', Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem shcrNonSessionArmsK_cost_le'' (S : Setup) (K : ℕ) :
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat)) (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrTestLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT) (finSidToNatExpr S .v0) (shcrRevSessLeg K)).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg).cost ≤ 19000 + 750 * K ∧
    (shcrLiftLegArmK S (P := .prod .nat .nat) (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg K)).cost ≤ 19000 + 750 * K := by
  have h1k := _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initPrin1KeyB_cost_le K
    (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, .nat])
    (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, .nat])
    (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
           _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.shcrStTy, .nat])
    .zero (.succ (.succ .zero))
  have hGenAct := shcrActiveGenSpkLeg_cost_le S K
  have hSid : (finSidToNatExpr S (.v0 : Expr pqAtomicOps (sidT S :: [shcrKindStTy, (pqKeyIndCodec S).Q]) _)).cost ≤ 40 := by
    simp only [finSidToNatExpr, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      AtomicPureOp.cost]
    norm_num [Nat.max_def]
  have hPayFin1 : (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost]
  have hPayPair : (finPairToNatE S.N_id S.N_recv (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [finPairToNatE, aop, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost]
  have hPayTriple : (finTripleToNatE S.N_id S.N_recv S.N_opk (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))), shcrKindStTy, (pqKeyIndCodec S).Q] _)).cost ≤ 40 := by
    simp [finTripleToNatE, aop, Expr.cost, Expr.v0, pqAtomicOps, _root_.ReductionDsl.atomicPureOps, AtomicPureOp.cost]
  have hPayUnit : (.unit : Expr pqAtomicOps [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] .unit).cost ≤ 40 := by
    show 1 ≤ 40; decide
  have hPayV0_32 : (.v0 : Expr pqAtomicOps [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] (PB 32)).cost ≤ 40 := by
    show 1 ≤ 40; decide
  exact ⟨shcrLiftLegArmK_cost_le'' S K _ _ hPayFin1
      (by simp only [shcrInitPrin1KeyLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.initPrinB_cost] at h1k ⊢; omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hPayFin1
      (by simp only [shcrCorruptLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.corruptB_cost]; omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hPayPair (by omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hPayTriple
      (by simp only [shcrGenOpkLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.genOpkB_cost]; omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hSid
      (by simp only [shcrTestLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.testB_cost]; omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hPayUnit
      (by simp only [shcrRevDhLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealDhB_true_cost]; omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hSid
      (by simp only [shcrRevSessLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealB_cost]; omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hPayV0_32
      (by simp only [shcrRegKeyLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.registerB_cost]; omega),
    shcrLiftLegArmK_cost_le'' S K _ _ hPayPair
      (by simp only [shcrRevSpkLeg, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.onBase_cost,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealSpkB_cost]; omega)⟩

private theorem dispatchKeyIndQ_cost_le'' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q)) (M : ℕ)
    (a1 a2 : Comp pqAtomicOps I (.base (.fin S.N_id) :: Γ) R)
    (a3 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (a4 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: Γ) R)
    (a5 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a6 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) :: Γ) R)
    (a7 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a8 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) :: Γ) R)
    (a9 : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a10 : Comp pqAtomicOps I (PB 192 :: Γ) R) (a11 : Comp pqAtomicOps I (.unit :: Γ) R)
    (a12 : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S :: Γ) R)
    (a13 : Comp pqAtomicOps I (PB 32 :: Γ) R)
    (a14 : Comp pqAtomicOps I (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: Γ) R)
    (hq : qE.cost ≤ 2) (h1 : a1.cost ≤ M) (h2 : a2.cost ≤ M) (h3 : a3.cost ≤ M) (h4 : a4.cost ≤ M)
    (h5 : a5.cost ≤ M) (h6 : a6.cost ≤ M) (h7 : a7.cost ≤ M) (h8 : a8.cost ≤ M)
    (h9 : a9.cost ≤ M) (h10 : a10.cost ≤ M) (h11 : a11.cost ≤ M) (h12 : a12.cost ≤ M)
    (h13 : a13.cost ≤ M) (h14 : a14.cost ≤ M) :
    (dispatchKeyIndQ S qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).cost ≤ M + 28 := by
  simp only [dispatchKeyIndQ, Comp.cost, compRename_cost, Expr.cost, Expr.v0]; omega

private theorem shcr1KeyKindHandleCH_fitsW (isPre : Bool) {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    Fits w (if isPre then (shcr1KeyKindHandlePreCH S b).cost else (shcr1KeyKindHandlePostCH S b).cost) := by
  let f := keyIndCoreFuels S b
  have hm : f.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hd : min f.M_on S.N_dh ≤ b.q_total := le_trans (Nat.min_le_left _ _) hm
  have hs : min f.M_on S.N_sess_tot ≤ b.q_total := le_trans (Nat.min_le_left _ _) hm
  have hb : bits f.roCap ≤ 165 := h.bits_roCap_le_165
  rcases shcrNonSessionArmsK_cost_le'' S f.M_on with ⟨h1, h2, h3, h4, h9, h11, h12, h13, h14⟩
  have h5p := shcrInitArmPostKH_cost_le'' S f.M_on f.roCap S.N_send_opk true
  have h6p := shcrInitArmPostKH_cost_le'' S f.M_on f.roCap S.N_send_no_opk false
  have h5r := shcrInitArmPreKH_cost_le'' S f.M_on f.roCap S.N_send_opk true
  have h6r := shcrInitArmPreKH_cost_le'' S f.M_on f.roCap S.N_send_no_opk false
  have h7 := shcrAccArmPostKH_cost_le'' S f.M_on f.roCap S.N_opk true
  have h8 := shcrAccArmPostKH_cost_le'' S f.M_on f.roCap S.N_no_opk false
  have h10 := shcrRoArmK_cost_le S f.roCap
  have hwInl : ∀ {Γ : List (Ty pqAtomicSig)} {A B : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqPrimIface Γ A),
      (Comp.bind c (.ret (.inl .v0 : Expr pqAtomicOps (A :: Γ) (.sum A B)))).cost = c.cost + 4 := fun _ => rfl
  let M := 40000 * b.q_total + 1000000
  have hq : (.v1 : Expr pqAtomicOps [shcrKindStTy, (pqKeyIndCodec S).Q] ((pqKeyIndCodec S).Q)).cost ≤ 2 := by
    show 1 ≤ 2; decide
  refine h.fits_q_linear ?_
  cases isPre with
  | false =>
    change (shcrKindHandlePostCH true S f.M_on f.roCap).cost ≤ _
    unfold shcrKindHandlePostCH; simp only [↓reduceIte]
    exact le_trans (dispatchKeyIndQ_cost_le'' S .v1 M _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq
      (le_trans h1 (by dsimp only [M]; omega)) (le_trans h2 (by dsimp only [M]; omega))
      (le_trans h3 (by dsimp only [M]; omega)) (le_trans h4 (by dsimp only [M]; omega))
      (le_trans h5p (by dsimp only [M]; omega)) (le_trans h6p (by dsimp only [M]; omega))
      (le_trans h7 (by dsimp only [M]; omega)) (le_trans h8 (by dsimp only [M]; omega))
      (le_trans h9 (by dsimp only [M]; omega)) (le_trans h10 (by dsimp only [M]; omega))
      (le_trans h11 (by dsimp only [M]; omega)) (le_trans h12 (by dsimp only [M]; omega))
      (le_trans h13 (by dsimp only [M]; omega)) (le_trans h14 (by dsimp only [M]; omega))) (by dsimp only [M]; omega)
  | true =>
    change (shcrKindHandlePreCH true S f.M_on f.roCap).cost ≤ _
    unfold shcrKindHandlePreCH; simp only [↓reduceIte]
    exact le_trans (dispatchKeyIndQ_cost_le'' S .v1 M _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq
      (by rw [hwInl]; exact (Nat.add_le_add_right h1 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h2 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h3 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h4 4).trans (by dsimp only [M]; omega))
      (le_trans h5r (by dsimp only [M]; omega)) (le_trans h6r (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h7 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h8 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h9 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h10 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h11 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h12 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h13 4).trans (by dsimp only [M]; omega))
      (by rw [hwInl]; exact (Nat.add_le_add_right h14 4).trans (by dsimp only [M]; omega))) (by dsimp only [M]; omega)

theorem pair_bytes_len_le_of_encode {x : Bytes × Bytes} {B : ℕ}
    (h : (BitCodec.encode x).length ≤ B) : x.1.length ≤ B ∧ x.2.length ≤ B := by
  change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ B at h
  rw [List.length_append,
    Computational.Proofs.WordRAM.Form1.PqPrimAnsBound.bytes_encode_length,
    Computational.Proofs.WordRAM.Form1.PqPrimAnsBound.bytes_encode_length] at h
  exact ⟨by omega, by omega⟩

private theorem lnLe_keyIndQ {S : Setup} {N : ℕ} (hS : SetupFits32 S)
    (q : KeyIndQuery S) : LNLe N ((pqKeyIndCodec S).Q) ((pqKeyIndCodec S).qenc q) := by
  have _ := hS
  cases q with
  | testSession s | revealSessionKey s => cases s <;> trivial
  | initiateOPK _ _ bu | initiateNoOPK _ _ bu =>
    rcases hop : bu.opkB? with _ | ⟨_, _⟩ <;>
      simp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec,
        _root_.ReductionDsl.keyIndQenc, _root_.ReductionDsl.bundleV, hop, LNLe, and_self]
  | acceptOPK _ _ _ hd | acceptNoOPK _ _ _ hd =>
    cases hop : hd.opkId? <;>
      simp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec,
        _root_.ReductionDsl.keyIndQenc, _root_.ReductionDsl.hdrV, hop, LNLe, and_self]
  | _ => trivial

private theorem envLeaf_dwScale_of_shcrCap : ∀ {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ},
    EnvLeaf ShcrCap ρ → EnvLeaf (DWScale 3650) ρ
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => ⟨leafAll_dwScale_of_shcrCap _ h.1, envLeaf_dwScale_of_shcrCap h.2⟩

private theorem kiShcr_raw_bundle {S : Setup} {b : QueryBudget} {w n N M₀ D : ℕ}
    (h : KiShcrWidthHyps S b w n) {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ out) (ρ : Env Γ)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b)
    (hM0 : M₀ ≤ N) (hD : D ≤ 3000) (hSmp : CompSimpleOK M₀ D c)
    (hCost : Fits w c.cost) (hDW : compOpsB opDWB c = true)
    (hSc : compOpsB opShcrCapB c = true) (hInR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c))
    (hEnvSc : EnvLeaf ShcrCap ρ) (hEnvLN : EnvLN N ρ) :
    compFitsW (I := pqPrimIface) w sEnc (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) c ρ ∧
    compQFit (I := pqAuthPrimIface) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (AuthPTagArgLen (3650 * kiTightArgMul)) (pqPrimToAuthC c) ρ ∧
    (∀ v ∈ gsupp pqPrimIface (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)) (wireEval c ρ),
      LeafAll ShcrCap out v ∧ LNLe (N + 3000) out v) := by
  have ⟨hFB, hFOp⟩ := h.fits_dw3650_consts
  have hEnvDW := envLeaf_dwScale_of_shcrCap hEnvSc
  have ⟨hfRaw, hlnRaw⟩ := compSimpleB_fitsW_and_ln (w := w) (K := 3650) (N_top := kiShcrNTop S b)
    (by have := h.hw64; omega) (by decide) h.fits_kiShcrNTop hFB hFOp c N ρ hSmp.1 hCost hEnvDW hEnvLN
    (le_trans hSmp.2.1 hM0) (le_trans (kiShcrNBase_ge_6400_3650 S b) hN0) (by have := hSmp.2.2; omega)
  have hqRaw := compQFit_pqPrimToAuthC_dwScale (K := 3650) (by decide) c hDW hInR ρ hEnvDW
  have hscRaw := (compLeaf (P := ShcrCap) (primPullA (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap))
    smpLeaf_shcrCap ansLeaf_shcrCap c ρ (compOps_of_sitesB opLeaf_shcrCap _ hSc) hEnvSc).2
  exact ⟨hfRaw, hqRaw, fun v hv => ⟨hscRaw v hv, lnLe_mono (by have := hSmp.2.2; omega) out (hlnRaw v hv)⟩⟩

private theorem kiShcr_unclamped_phase {S : Setup} {b : QueryBudget} {w n N D : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ out) (ρ : Env Γ)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b) (hD : D ≤ 3000)
    (hSmp : CompSimpleOK (2 ^ 32) D c) (hCost : Fits w c.cost)
    (hDW : compOpsB opDWB c = true) (hSc : compOpsB opShcrCapB c = true)
    (hInR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c))
    (hEnvSc : EnvLeaf ShcrCap ρ) (hEnvLN : EnvLN N ρ) :
    compFitsW (I := kiPrJ w hw0) w sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) ρ ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) ρ),
      LeafAll ShcrCap out v ∧ LNLe (N + 3000) out v := by
  have hfs : ∀ s0 a, support (pqBaseSampFn w hw0 s0 a) ⊆ support (pqAuthPrimIface.smp.samp s0 a) :=
    fun s0 a => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s0 a)).subset
  have ⟨hW1, hWCap⟩ := h.widenRoom_dw3650
  have ⟨hfRaw, hqRaw, hOut⟩ := kiShcr_raw_bundle h c ρ hN0 hNT
    (le_trans (kiShcrNBase_ge_two_pow_32 S b) hN0) hD hSmp hCost hDW hSc hInR hEnvSc hEnvLN
  exact ⟨compFitsW_canonAuthPrimReSamp_const (pqBaseSampFn w hw0) hfs tightWidths keyIndAnsCap
      hW1 hWCap _ hInR ρ hqRaw (compFitsW_pqPrimToAuthC w _ _ _ hfRaw),
    fun v hv => hOut v (gsupp_canonKiPrim_subset hw0 keyIndAnsCap c hInR ρ hv)⟩

/-- **1/6 (`init`): `compFitsW` + `ShcrCap` + `LNLe` preservation** on `(canonKiShcrHR2 S b w hw0).init`
under `KiShcrWidthHyps S b w n` (zero `n ≤ ramWireMax`!). -/
theorem kiShcr_fitsW_and_reach_init {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) {x : Bytes × Bytes}
    (hx : ((shcrWire (keyIndGame S)).cIn₁.encode x).length ≤ keyIndNIO n) :
    compFitsW (I := kiPrJ w hw0) w sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).init (.cons x .nil) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).init (.cons x .nil)),
      LeafAll ShcrCap shcrKindStTy v.2 ∧ LNLe (kiShcrNBase S b + 3000) shcrKindStTy v.2 := by
  have hfs : ∀ s a, support (pqBaseSampFn w hw0 s a) ⊆ support (pqAuthPrimIface.smp.samp s a) :=
    fun s a => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s a)).subset
  obtain ⟨hx1, hx2⟩ := pair_bytes_len_le_of_encode hx
  have ⟨hW1, hWCap⟩ := h.widenRoom_dw3650
  have ⟨hfRaw, hqRaw, hOut⟩ := kiShcr_raw_bundle h (shcr1KeyKindInitC S b)
    (.cons (clampFixedVal (.prod (PB 1568) (PB 3168)) x) .nil)
    le_rfl (by unfold kiShcrNTop; omega) le_rfl (by decide) (compSimpleOK_init S b)
    (shcr1KeyKindInitC_fitsW h) (shcrKH_dw_init S b) (shcrKH_sc_init S b)
    (shcrKH_toAuth_inRange S b).init ⟨shcrCap_clampIn1 x, trivial⟩ ⟨⟨trivial, trivial⟩, trivial⟩
  refine ⟨?_, fun v hv => ?_⟩
  · dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2]
    refine compFitsW_canonAuthPrimReSamp_const (pqBaseSampFn w hw0) hfs tightWidths keyIndAnsCap
      hW1 hWCap _ (shcrKH_clampPhase1_inRange S b) (.cons x .nil) ?_ ?_
    · rw [PqCanonClampIn.pqPrimToAuthC_clampPhase1]; exact compQFit_clampPhase1_pair _ _ 1568 3168 _ x hqRaw
    · rw [PqCanonClampIn.pqPrimToAuthC_clampPhase1]
      exact compFitsW_clampPhase1_pair h.widenRoom_nIO _ 1568 3168 _ x hx1 hx2 (compFitsW_pqPrimToAuthC w _ _ _ hfRaw)
  · have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap (clampPhase1 (shcr1KeyKindInitC S b))
      (shcrKH_clampPhase1_inRange S b) (.cons x .nil) hv
    rw [wireEval_clampPhase1] at hv0
    exact ⟨(hOut v hv0).1.2, (hOut v hv0).2.2⟩

/-- **2/6 (`chDone`): `compFitsW` + `ShcrCap` preservation** on `(canonKiShcrHR2 S b w hw0).chDone`. -/
theorem kiShcr_fitsW_and_reach_cd {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b)
    {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    (hsLN : LNLe N shcrKindStTy s) (c : Bool) :
    compFitsW (I := kiPrJ w hw0) w sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).chDone (.cons s (.cons c .nil)) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).chDone (.cons s (.cons c .nil))),
      v.length ≤ 116508 := by
  have ⟨hf, ho⟩ := kiShcr_unclamped_phase h hw0 shcrKindChDoneC (.cons s (.cons c .nil)) hN0 hNT
    (by decide) compSimpleOK_chDone (shcrKindChDoneC_fitsW h) (shcrKH_dw_chDone S b)
    (shcrKH_sc_chDone S b) (shcrKH_toAuth_inRange S b).chDone ⟨hsSc, trivial, trivial⟩ ⟨hsLN, trivial, trivial⟩
  exact ⟨hf, fun v hv => (ho v hv).1⟩

/-- **3/6 (`handlePre`): `compFitsW` + `ShcrCap` + `LNLe` preservation** on
`(canonKiShcrHR2 S b w hw0).handlePre` at `nQ ≤ ramWireMax`. -/
theorem kiShcr_fitsW_and_reach_pre {S : Setup} {b : QueryBudget} {w n nQ N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) (hnQ : nQ ≤ ramWireMax)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b)
    {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    (hsLN : LNLe N shcrKindStTy s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ nQ) :
    compFitsW (I := kiPrJ w hw0) w sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePre
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      match v with
      | .inl (_, s') =>
        LeafAll ShcrCap shcrKindStTy s' ∧ LNLe (N + 3000) shcrKindStTy s'
      | .inr (c, pv, s') =>
        c.length ≤ 116508 ∧
        LeafAll ShcrCap (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv ∧
        LNLe (N + 3000) (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv ∧
        LeafAll ShcrCap shcrKindStTy s' ∧ LNLe (N + 3000) shcrKindStTy s' := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2, shcrKeyInd1KeyKindAtomicProgH]
  have ⟨hf, ho⟩ := kiShcr_unclamped_phase h hw0 (shcr1KeyKindHandlePreCH S b)
    (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) hN0 hNT h.compLND_phase_le
    (compSimpleOK_handlePre h.setup32 b) (shcr1KeyKindHandleCH_fitsW true h)
    (shcrKH_dw_handlePre S b) (shcrKH_sc_handlePre S b) (shcrKH_toAuth_inRange S b).handlePre
    ⟨hsSc, shcrCap_keyIndQ hnQ ht, trivial⟩ ⟨hsLN, lnLe_keyIndQ h.setup32 t, trivial⟩
  refine ⟨hf, fun v hv => ?_⟩
  have ⟨hsc, hln⟩ := ho v hv
  rcases v with ⟨_, _⟩ | ⟨_, _, _⟩
  · exact ⟨hsc.2, hln.2⟩
  · exact ⟨hsc.1, hsc.2.1, hln.2.1, hsc.2.2, hln.2.2⟩

set_option linter.constructorNameAsVariable false in
/-- **4/6 (`resume`): `compFitsW` + `ShcrCap` + `LNLe` preservation** on
`(canonKiShcrHR2 S b w hw0).resume` under `KiShcrWidthHyps S b w n` (zero `n ≤ ramWireMax`!). -/
theorem kiShcr_fitsW_and_reach_res {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b)
    {s : shcrKindStTy.denote}
    {pv : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy).denote}
    (hsSc : LeafAll ShcrCap shcrKindStTy s) (hsLN : LNLe N shcrKindStTy s)
    (hpSc : LeafAll ShcrCap (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv)
    (hpLN : LNLe N (embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) pv)
    {y : Bytes × Bytes} (hy : ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n) :
    compFitsW (I := kiPrJ w hw0) w sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil))) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      LeafAll ShcrCap shcrKindStTy v.2 ∧ LNLe (N + 3000) shcrKindStTy v.2 := by
  have hfs : ∀ s0 a, support (pqBaseSampFn w hw0 s0 a) ⊆ support (pqAuthPrimIface.smp.samp s0 a) :=
    fun s0 a => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s0 a)).subset
  obtain ⟨hy1, hy2⟩ := pair_bytes_len_le_of_encode hy
  have ⟨hW1, hWCap⟩ := h.widenRoom_dw3650
  have ⟨hfRaw, hqRaw, hOut⟩ := kiShcr_raw_bundle h (shcr1KeyKindResumeCH S b)
    (.cons s (.cons pv (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))
    hN0 hNT (le_trans (kiShcrNBase_ge_two_pow_32 S b) hN0) h.compLND_phase_le
    (compSimpleOK_resume S b) (shcr1KeyKindResumeCH_fitsW h) (shcrKH_dw_resume S b)
    (shcrKH_sc_resume S b) (shcrKH_toAuth_inRange S b).resume
    ⟨hsSc, hpSc, shcrCap_clampIn2 y, trivial⟩ ⟨hsLN, hpLN, ⟨trivial, trivial⟩, trivial⟩
  have hf1 : FitsWHold (kiPrJ w hw0) w (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b)))))
      (.cons s (.cons pv (.cons y .nil))) :=
    ⟨compFitsW_canonAuthPrimReSamp_const (pqBaseSampFn w hw0) hfs tightWidths keyIndAnsCap
      hW1 hWCap _ (shcrKH_clampPhase3_resume_inRange S b) (.cons s (.cons pv (.cons y .nil)))
      (by rw [PqCanonClampIn.pqPrimToAuthC_clampPhase3]
          exact compQFit_clampPhase3_pair (t₀ := shcrKindStTy)
            (t₁ := embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) _ _ 32 1568 _ s pv y hqRaw)
      (by rw [PqCanonClampIn.pqPrimToAuthC_clampPhase3]
          exact compFitsW_clampPhase3_pair (t₀ := shcrKindStTy)
            (t₁ := embedTy _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy)
            h.widenRoom_nIO _ 32 1568 _ s pv y hy1 hy2 (compFitsW_pqPrimToAuthC w _ _ _ hfRaw))⟩
  have hf2 : FitsWHold (kiPrJ w hw0) w (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil))) := hf1
  exact ⟨hf2.ok, ball_of_bex_heq rfl rfl HEq.rfl HEq.rfl (gsupp_canonKiShcrHR2_resume_bex S b hw0 s pv y)
      fun v hv0 => ⟨(hOut v hv0).1.2, (hOut v hv0).2.2⟩⟩

/-- **5/6 (`handlePost`): `compFitsW` + `ShcrCap` + `LNLe` preservation** on
`(canonKiShcrHR2 S b w hw0).handlePost` at `nQ ≤ ramWireMax`. -/
theorem kiShcr_fitsW_and_reach_post {S : Setup} {b : QueryBudget} {w n nQ N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) (hnQ : nQ ≤ ramWireMax)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b)
    {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    (hsLN : LNLe N shcrKindStTy s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ nQ) :
    compFitsW (I := kiPrJ w hw0) w sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ∧
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePost
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      LeafAll ShcrCap shcrKindStTy v.2 ∧ LNLe (N + 3000) shcrKindStTy v.2 := by
  dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2, clampIn2, shcrKeyInd1KeyKindAtomicProgH]
  have ⟨hf, ho⟩ := kiShcr_unclamped_phase h hw0 (shcr1KeyKindHandlePostCH S b)
    (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) hN0 hNT h.compLND_phase_le
    (compSimpleOK_handlePost h.setup32 b) (shcr1KeyKindHandleCH_fitsW false h)
    (shcrKH_dw_handlePost S b) (shcrKH_sc_handlePost S b) (shcrKH_toAuth_inRange S b).handlePost
    ⟨hsSc, shcrCap_keyIndQ hnQ ht, trivial⟩ ⟨hsLN, lnLe_keyIndQ h.setup32 t, trivial⟩
  exact ⟨hf, fun v hv => ⟨(ho v hv).1.2, (ho v hv).2.2⟩⟩

set_option linter.constructorNameAsVariable false in
/-- **6/6 (`finish`): `compFitsW` + output byte-length `≤ 116508`** on
`(canonKiShcrHR2 S b w hw0).finish` under `KiShcrWidthHyps S b w n` (zero `n ≤ ramWireMax`!). -/
theorem kiShcr_fitsW_and_reach_fin {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w)
    (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 3000 ≤ kiShcrNTop S b)
    {s : shcrKindStTy.denote} (hsSc : LeafAll ShcrCap shcrKindStTy s)
    (hsLN : LNLe N shcrKindStTy s) (c : Bool)
    {y : Bytes × Bytes} (hy : ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n) :
    compFitsW (I := kiPrJ w hw0) w sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).finish (.cons s (.cons c (.cons y .nil))) ∧
    ∀ o ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).finish (.cons s (.cons c (.cons y .nil)))),
      o.length ≤ 116508 := by
  have hfs : ∀ s0 a, support (pqBaseSampFn w hw0 s0 a) ⊆ support (pqAuthPrimIface.smp.samp s0 a) :=
    fun s0 a => (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s0 a)).subset
  obtain ⟨hy1, hy2⟩ := pair_bytes_len_le_of_encode hy
  have ⟨hW1, hWCap⟩ := h.widenRoom_dw3650
  have ⟨hfRaw, hqRaw, hOut⟩ := kiShcr_raw_bundle h (shcrKindFinishC (keyIndCoreFuels S b).M_on)
    (.cons s (.cons c (.cons (clampFixedVal (.prod (PB 32) (PB 1568)) y) .nil)))
    hN0 hNT (le_trans (kiShcrNBase_ge_two_pow_32 S b) hN0) (by decide)
    (compSimpleOK_finish S b) (shcrKindFinishC_fitsW h) (shcrKH_dw_finish S b)
    (shcrKH_sc_finish S b) (shcrKH_toAuth_inRange S b).finish
    ⟨hsSc, trivial, shcrCap_clampIn2 y, trivial⟩ ⟨hsLN, trivial, ⟨trivial, trivial⟩, trivial⟩
  have hf1 : FitsWHold (kiPrJ w hw0) w (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcrKindFinishC (keyIndCoreFuels S b).M_on)))))
      (.cons s (.cons c (.cons y .nil))) :=
    ⟨compFitsW_canonAuthPrimReSamp_const (pqBaseSampFn w hw0) hfs tightWidths keyIndAnsCap
      hW1 hWCap _ (shcrKH_clampPhase3_finish_inRange S b) (.cons s (.cons c (.cons y .nil)))
      (by rw [PqCanonClampIn.pqPrimToAuthC_clampPhase3]
          exact compQFit_clampPhase3_pair (t₀ := shcrKindStTy) (t₁ := .bool) _ _ 32 1568 _ s c y hqRaw)
      (by rw [PqCanonClampIn.pqPrimToAuthC_clampPhase3]
          exact compFitsW_clampPhase3_pair (t₀ := shcrKindStTy) (t₁ := .bool)
            h.widenRoom_nIO _ 32 1568 _ s c y hy1 hy2 (compFitsW_pqPrimToAuthC w _ _ _ hfRaw))⟩
  have hf2 : FitsWHold (kiPrJ w hw0) w (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0).finish (.cons s (.cons c (.cons y .nil))) := hf1
  exact ⟨hf2.ok, ball_of_bex_heq rfl rfl HEq.rfl HEq.rfl (gsupp_canonKiShcrHR2_finish_bex S b hw0 s c y)
      fun o ho => (hOut o ho).1⟩

end PhaseFitsWAndReach

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
