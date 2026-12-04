/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import sess*Op appear in exported sharpEW simp theorems
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8State  -- proof-setup: allow-public-import sOp* / liftFig8Expr appear in exported sharpEW simp theorems
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import elimDynRed / instDynRed / pureOpLiftSession appear in exported sharp transfer theorems
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import sessBaseIface / sessReSampFn appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode / sessSmallTag appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import *_opCap QueryCodes appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceCore  -- proof-setup: allow-public-import QueryLBy / liftCompLen / pureOpLenTight / sessOpWTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceQC  -- proof-setup: allow-public-import f8ChalTagLen / dfChalTagLen appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight  -- proof-setup: allow-public-import eWeight / cWeight / sessEW / sessCW appear in exported sharp weight theorems
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SessCapTagEntry
import Computational.Proofs.WordRAM.Session.TightAdviceMacro

/-!
# Sharp Per-Op `QueryLBy` and Macro-Weight Transfer (`Session/TightAdviceSharp`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Refines the coarse uniform `1100`-instruction primitive query-code bound in `TightAdviceQC` and the
uniform `bytesLit`-348 overcharge in `TightAdviceWeight`:
* Sharp per-op `sessBaseTagLenSharp` (`200` on `ptEnc`/`samplePt`, `170`–`310` on `grp`, `250` on
  `ptDec`, `300` on `curve`, `240`–`660` on non-HMAC `sym`, `500` on `hmacSha256Op w` for
  `w < 1024`, `280`–`640` on flat `spqr`, `1620` on `.spqrChainFromVn`, `2850` on
  `.spqrChainAddEpoch`), reducing crypto-op weight by 3×–6×.
* Restricts the `.lIds66` dynamic-literal padding (`348` / `21100`) strictly to `.bytesLit 66 _`,
  saving `119,206` weight units on every `bytesLit` of width `≠ 66`.
* Supplies `sharpEW`/`sharpCW` monotonicity transfers from `TightAdviceWeight` (`sessEW`/`sessCW`),
  exact `1×` `elimDyn`→`instDyn` transfer, and sharp `QueryLBy` proofs for all 7 `*_opCap` query
  codes.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec natToBits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp Comp
  CostedReduction Expr FSAEADTag Iface SMTag SMTagDF Ty atomicFig8Ops atomicSamplers atomicSessionOps
  atomicSig ckaTargetIface fig8SmIface fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessCurveOp sessGroupOp
  sessPtDecOp sessPtEncOp sessPureOp sessSpqrKemOp sessSymOp)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (liftFig8Expr sOpCurve sOpGrp
  sOpPtDec sOpPtEnc sOpPure sOpSpqr sOpSym)
open Computational.Proofs.ReductionDsl.OpQuery (SampQTbl TEmbed withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum curveTbl fig8Tbl fsTbl
  grpTbl ptDecTbl ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (foldrBLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalPrefix ckaChalSer curveOpDomSer
  fig8SmChalPrefix fig8SmChalSer fig8SmDFChalPrefix fig8SmDFChalSer fsaeadChalPrefix
  fsaeadHeaderChalSer grpOpDomSer prngChalPrefix prngChalSer ptDecDomSer ptEncDomSer samplePtDomSer
  sessOpTagBits sessOpTagBits_eq spqrFlatOpDomSer symOpDomSer)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynExtOps elimDynComp elimDynExpr elimDynRed
  instDynComp instDynExpr instDynRed pureOpLiftFig8 pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (crPostExpr f8ChalQC_at fsChalQC_at
  mkNativeChalQueryCodeCap_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ptStbl sessBaseIface sessPtIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkNativeChalQueryCode mkSessPrimTagCode
  mkSessQueryCodeOfChal reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  navLen navStepsLen prefixedFlatSer_len_eq sLayPtCapLen sLayPtDesLenCap_eq sLayPtDesLen_eq
  sLayPtPlainLen sessSmallTag)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8ChalQC_tight fsChalQC_tight
  mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withBaseSmp)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessPrimTagCodePt
  mkSessQueryCodeAll)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (sessDomSer_len_eq'
  sessOpTagBits_len_le_of_small spqrChainAddEpochDomSer_len_eq spqrChainAddEpoch_cod_plainLen)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaSessQueryCode_opCap dfChalQC_tight
  dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8ChalQC_tight35 f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fsSessQueryCode_opCap mkSessQueryCodeAll_opCap mkSessQueryCodeOfChal_opCap
  prngSessQueryCode_opCap)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (QueryLBy compOpW_mono liftCompLen
  liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight sessOpLenTight sessOpWTight
  tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (macroCompLen macroExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceQC (dfChalTagLen f8ChalTagLen)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (cWeight cWeight_mono eWeight
  eWeight_mono eWeight_op liftExprLen_le_macroExprLen liftOpMacroL liftQueryMacroL liftSampMacroL
  pureOpMacroLDyn pureOpWCap sessCW sessEW sessOpMacroLDyn sessOpWCap sessOpWTight_le_cap sessSampM
  tightExprLen_le_macroExprLen_of_qFree)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-! ## §1. Sharp Per-Op `QueryLBy` for `Fig8Compile.sessBaseIface` -/

section SharpQueryLBy

private theorem flatMap_two_length : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]).length = 2 * bs.length
  | [] => rfl
  | _ :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons,
        flatMap_two_length bs]
      omega

private theorem natToBits_len_le : ∀ k n : ℕ, n < 2 ^ k → (natToBits n).length ≤ k
  | _, 0, _ => by simp [natToBits]
  | 0, n + 1, h => by omega
  | k + 1, n + 1, h => by
      rw [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (natToBits_len_le k ((n + 1) / 2) hdiv)

private theorem encode_nat_len_le {n k : ℕ} (h : n < 2 ^ k) :
    (BitCodec.encode n).length ≤ 2 * k + 2 := by
  change (((natToBits n).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
  rw [List.length_append, flatMap_two_length]
  have := natToBits_len_le k n h
  simp only [List.length_cons, List.length_nil]
  omega

private theorem sessOpTagBits_hmac_small (w : ℕ+) (hw : w.val < 1024) :
    (sessOpTagBits (.sym (.hmacSha256Op w))).length ≤ 26 := by
  rw [sessOpTagBits_eq]
  change (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode w.val)).length ≤ 26
  have h0 : (BitCodec.encode (0 : Nat)).length ≤ 2 := encode_nat_len_le (k := 0) (by decide)
  have hw' : (BitCodec.encode w.val).length ≤ 22 := encode_nat_len_le (k := 10) (by omega)
  rw [List.length_append, List.length_append]
  omega

private theorem sessOpTagBits_ptEnc_le6 : (sessOpTagBits .ptEnc).length ≤ 6 := by
  rw [sessOpTagBits_eq]
  exact encode_nat_len_le (n := 3) (k := 2) (by decide)

private theorem sessOpTagBits_ptDec_le8 : (sessOpTagBits .ptDec).length ≤ 8 := by
  rw [sessOpTagBits_eq]
  exact encode_nat_len_le (n := 4) (k := 3) (by decide)

private theorem sessOpTagBits_samplePt_le8 : (sessOpTagBits .samplePt).length ≤ 8 := by
  rw [sessOpTagBits_eq]
  exact encode_nat_len_le (n := 6) (k := 3) (by decide)

private theorem sessOpTagBits_curve_le12 (o : AtomicCurveCheckOp) :
    (sessOpTagBits (.curve o)).length ≤ 12 := by
  rw [sessOpTagBits_eq]
  have h5 : (BitCodec.encode (5 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
  have h1 : (BitCodec.encode (SessionPrim.curveOpList.idxOf o)).length ≤ 4 := by
    cases o <;> exact encode_nat_len_le (k := 1) (by decide)
  change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (SessionPrim.curveOpList.idxOf o)).length ≤ 12
  rw [List.length_append]; omega

private theorem sessOpTagBits_sym_sharp (o : AtomicSymOp) (hne : ∀ w, o ≠ .hmacSha256Op w) :
    (sessOpTagBits (.sym o)).length ≤
      match o with
      | .sessionKeyPairGen => 6
      | .sessionRootCreateChain | .chainStep => 8
      | .deriveMsgKeys | .aes256CbcEnc | .aes256CbcDec | .signalMsgEncode => 10
      | _ => 12 := by
  rw [sessOpTagBits_eq]
  have h0 : (BitCodec.encode (0 : Nat)).length ≤ 2 := encode_nat_len_le (k := 0) (by decide)
  cases o with
  | hmacSha256Op w => exact absurd rfl (hne w)
  | sessionKeyPairGen =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .sessionKeyPairGen + 1)).length ≤ 6
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .sessionKeyPairGen + 1) (k := 1) (by decide)
      omega
  | sessionRootCreateChain =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .sessionRootCreateChain + 1)).length ≤ 8
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .sessionRootCreateChain + 1) (k := 2) (by decide)
      omega
  | chainStep =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .chainStep + 1)).length ≤ 8
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .chainStep + 1) (k := 2) (by decide)
      omega
  | deriveMsgKeys =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .deriveMsgKeys + 1)).length ≤ 10
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .deriveMsgKeys + 1) (k := 3) (by decide)
      omega
  | aes256CbcEnc =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256CbcEnc + 1)).length ≤ 10
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .aes256CbcEnc + 1) (k := 3) (by decide)
      omega
  | aes256CbcDec =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256CbcDec + 1)).length ≤ 10
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .aes256CbcDec + 1) (k := 3) (by decide)
      omega
  | signalMsgEncode =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .signalMsgEncode + 1)).length ≤ 10
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .signalMsgEncode + 1) (k := 3) (by decide)
      omega
  | signalMsgVerifyMac =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .signalMsgVerifyMac + 1)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .signalMsgVerifyMac + 1) (k := 4) (by decide)
      omega
  | aes256EncBlock =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256EncBlock + 1)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .aes256EncBlock + 1) (k := 4) (by decide)
      omega
  | aes256DecBlock =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf .aes256DecBlock + 1)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.symOpList.idxOf .aes256DecBlock + 1) (k := 4) (by decide)
      omega

private theorem sessOpTagBits_grp_sharp (o : AtomicGroupOp) :
    (sessOpTagBits (.grp o)).length ≤
      match o with
      | .ptBase => 6
      | .ptLam => 8
      | .ptDh | .ptIsZero => 10
      | _ => 12 := by
  rw [sessOpTagBits_eq]
  have h1 : (BitCodec.encode (1 : Nat)).length ≤ 4 := encode_nat_len_le (k := 1) (by decide)
  cases o with
  | ptBase =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .ptBase)).length ≤ 6
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .ptBase) (k := 0) (by decide)
      omega
  | ptLam =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .ptLam)).length ≤ 8
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .ptLam) (k := 1) (by decide)
      omega
  | ptDh =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .ptDh)).length ≤ 10
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .ptDh) (k := 2) (by decide)
      omega
  | ptIsZero =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .ptIsZero)).length ≤ 10
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .ptIsZero) (k := 2) (by decide)
      omega
  | ptEq =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .ptEq)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .ptEq) (k := 3) (by decide)
      omega
  | ptEncBytes =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .ptEncBytes)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .ptEncBytes) (k := 3) (by decide)
      omega
  | extractPrfTag =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .extractPrfTag)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .extractPrfTag) (k := 3) (by decide)
      omega
  | rootExpandPrg =>
      change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf .rootExpandPrg)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.grpOpList.idxOf .rootExpandPrg) (k := 3) (by decide)
      omega

private theorem sessOpTagBits_spqr_sharp (o : AtomicSpqrKemOp) :
    (sessOpTagBits (.spqr o)).length ≤
      match o with
      | .spqrV1InitOp => 8
      | .spqrNegotiateInit => 10
      | .spqrBraidSend | .spqrBraidRecv => 12
      | .spqrChainFromVn | .spqrChainAddEpoch | .spqrChainNextKey | .kem768FromSeed => 14
      | _ => 16 := by
  rw [sessOpTagBits_eq]
  have h2 : (BitCodec.encode (2 : Nat)).length ≤ 6 := encode_nat_len_le (k := 2) (by decide)
  cases o with
  | spqrV1InitOp =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrV1InitOp)).length ≤ 8
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .spqrV1InitOp) (k := 0) (by decide)
      omega
  | spqrNegotiateInit =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrNegotiateInit)).length ≤ 10
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .spqrNegotiateInit) (k := 1) (by decide)
      omega
  | spqrBraidSend =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrBraidSend)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .spqrBraidSend) (k := 2) (by decide)
      omega
  | spqrBraidRecv =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrBraidRecv)).length ≤ 12
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .spqrBraidRecv) (k := 2) (by decide)
      omega
  | spqrChainFromVn =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrChainFromVn)).length ≤ 14
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .spqrChainFromVn) (k := 3) (by decide)
      omega
  | spqrChainAddEpoch =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrChainAddEpoch)).length ≤ 14
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .spqrChainAddEpoch) (k := 3) (by decide)
      omega
  | spqrChainNextKey =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .spqrChainNextKey)).length ≤ 14
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .spqrChainNextKey) (k := 3) (by decide)
      omega
  | kem768FromSeed =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .kem768FromSeed)).length ≤ 14
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .kem768FromSeed) (k := 3) (by decide)
      omega
  | kem768Encaps1 =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .kem768Encaps1)).length ≤ 16
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .kem768Encaps1) (k := 4) (by decide)
      omega
  | kem768Encaps2 =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .kem768Encaps2)).length ≤ 16
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .kem768Encaps2) (k := 4) (by decide)
      omega
  | kem768Decaps =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .kem768Decaps)).length ≤ 16
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .kem768Decaps) (k := 4) (by decide)
      omega
  | kem768ValidPk =>
      change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (SessionPrim.spqrOpList.idxOf .kem768ValidPk)).length ≤ 16
      rw [List.length_append]
      have := encode_nat_len_le (n := SessionPrim.spqrOpList.idxOf .kem768ValidPk) (k := 4) (by decide)
      omega

/-- Sharp `lQ + 6` bound for each `AtomicSymOp`. -/
@[expose] def sessSymTagLenSharp : AtomicSymOp → ℕ
  | .sessionKeyPairGen => 240
  | .aes256EncBlock | .aes256DecBlock => 300
  | .aes256CbcDec => 340
  | .aes256CbcEnc | .sessionRootCreateChain => 360
  | .chainStep => 370
  | .signalMsgVerifyMac => 430
  | .deriveMsgKeys => 470
  | .signalMsgEncode => 660
  | .hmacSha256Op w => if w.val < 1024 then 500 else 1070

/-- Sharp `lQ + 6` bound for each `AtomicGroupOp`. -/
@[expose] def sessGrpTagLenSharp : AtomicGroupOp → ℕ
  | .ptBase => 170
  | .ptLam => 190
  | .ptIsZero => 230
  | .ptDh => 280
  | .ptEq => 290
  | _ => 310

/-- Sharp `lQ + 6` bound for each `AtomicSpqrKemOp`. -/
@[expose] def sessSpqrTagLenSharp : AtomicSpqrKemOp → ℕ
  | .spqrV1InitOp => 280
  | .kem768ValidPk => 330
  | .kem768Decaps | .kem768Encaps2 | .spqrNegotiateInit => 430
  | .spqrChainNextKey | .kem768FromSeed | .kem768Encaps1 | .spqrBraidRecv => 570
  | .spqrBraidSend => 640
  | .spqrChainFromVn => 1620
  | .spqrChainAddEpoch => 2850

/-- Sharp per-tag query-code length bound on `Fig8Compile.sessBaseIface`. -/
@[expose] def sessBaseTagLenSharp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (chalLen : I.Tag → ℕ) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inl _)))), _⟩ => 200
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => sessSymTagLenSharp o
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => sessGrpTagLenSharp o
  | .inl ⟨.inl (.inr (.inl _)), _⟩ => 250
  | .inl ⟨.inl (.inr (.inr _)), _⟩ => 300
  | .inl ⟨.inr o, _⟩ => sessSpqrTagLenSharp o
  | .inr (.inl _) => 200
  | .inr (.inr g₀) => chalLen g₀
  | _ => 1100

private theorem sessBaseTagLenSharp_ge_6 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {chalLen : I.Tag → ℕ} (h6 : ∀ g₀, 6 ≤ chalLen g₀)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    6 ≤ sessBaseTagLenSharp chalLen g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · dsimp only [sessBaseTagLenSharp]; omega
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessSymTagLenSharp]; (try split_ifs) <;> omega)
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessGrpTagLenSharp]; omega)
  · dsimp only [sessBaseTagLenSharp]; omega
  · dsimp only [sessBaseTagLenSharp]; omega
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessSpqrTagLenSharp]; omega)
  · dsimp only [sessBaseTagLenSharp]; omega
  · exact h6 g₀

private theorem mkSessPrimTagCode_lQ_eq' {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : Computational.Proofs.WordRAM.Native.SerI.NSerI w
      (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      Computational.Proofs.WordRAM.Compile.QueryG.regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    (mkSessPrimTagCode (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap (g := g) S0 hcod).2.1 =
      (5 + S0.len + 5) + 5 +
        (8 + sLayPtPlainLen ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) + 12 := by
  dsimp only [mkSessPrimTagCode]; rw [sLayPtDesLen_eq]

private theorem mkSessPrimTagCodePt_lQ_eq' {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
    {g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag}
    (S0 : Computational.Proofs.WordRAM.Native.SerI.NSerI w
      (Computational.Proofs.WordRAM.Native.PqLay.aEnc ℓ Pt)
      Computational.Proofs.WordRAM.Compile.QueryG.regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hcod : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g).NoTbl) :
    (mkSessPrimTagCodePt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 cap (g := g) S0 hcod).2.1 =
      (5 + S0.len + 5) + 5 +
        (8 + sLayPtPlainLen ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) + 1) + 12 := by
  dsimp only [mkSessPrimTagCodePt]; rw [sLayPtDesLen_eq]

private theorem flatPrim_lQ_le_sharp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
    (cap : ℕ) (chalQC : QueryCode I) {chalLen : I.Tag → ℕ}
    (hChal : ∀ g₀ : I.Tag, chalQC.lQ g₀ + 6 ≤ chalLen g₀)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hs : sessSmallTag g = true) :
    (mkSessQueryCodeOfChal hI w hw0 cap chalQC).lQ g + 6 ≤ sessBaseTagLenSharp chalLen g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · have htag := sessOpTagBits_ptEnc_le6
    dsimp only [mkSessQueryCodeOfChal, sessBaseTagLenSharp]
    erw [mkSessPrimTagCode_lQ_eq']
    dsimp only [ptEncDomSer]
    erw [sessDomSer_len_eq' w [false] .ptEnc rfl]
    rw [List.length_append]
    dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
      Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
      fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
      spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
      navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
    omega
  · by_cases hH : ∃ w_tag, o = .hmacSha256Op w_tag
    · rcases hH with ⟨w_tag, rfl⟩
      dsimp only [mkSessQueryCodeOfChal, sessBaseTagLenSharp, sessSymTagLenSharp]
      erw [mkSessPrimTagCode_lQ_eq']
      dsimp only [symOpDomSer]
      erw [sessDomSer_len_eq' w [false] (.sym (.hmacSha256Op w_tag)) rfl]
      rw [List.length_append]
      dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
        navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
      split_ifs with hw
      · have htag := sessOpTagBits_hmac_small w_tag hw
        generalize (sessOpTagBits _).length = tl at htag ⊢; omega
      · have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
        generalize (sessOpTagBits _).length = tl at htag ⊢; omega
    · have htag := sessOpTagBits_sym_sharp o (fun w hw => hH ⟨w, hw⟩)
      cases o with
      | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
      | _ =>
          dsimp only [mkSessQueryCodeOfChal, sessBaseTagLenSharp, sessSymTagLenSharp] at htag ⊢
          erw [mkSessPrimTagCode_lQ_eq']
          dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [false] (.sym _) rfl]
          rw [List.length_append]
          dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
            Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
            fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
            spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
            navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
          generalize (sessOpTagBits _).length = tl at htag ⊢
          omega
  · have htag := sessOpTagBits_grp_sharp o
    cases o <;>
      (dsimp only [mkSessQueryCodeOfChal, sessBaseTagLenSharp, sessGrpTagLenSharp] at htag ⊢
       erw [mkSessPrimTagCode_lQ_eq']
       dsimp only [grpOpDomSer]
       erw [sessDomSer_len_eq' w [false] (.grp _) rfl]
       rw [List.length_append]
       dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
         Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
         fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
         spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
         navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
       generalize (sessOpTagBits _).length = tl at htag ⊢
       omega)
  · have htag := sessOpTagBits_ptDec_le8
    dsimp only [mkSessQueryCodeOfChal, sessBaseTagLenSharp]
    erw [mkSessPrimTagCode_lQ_eq']
    dsimp only [ptDecDomSer]
    erw [sessDomSer_len_eq' w [false] .ptDec rfl]
    rw [List.length_append]
    dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
      Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
      fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
      spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
      navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
    generalize (sessOpTagBits _).length = tl at htag ⊢
    omega
  · have htag := sessOpTagBits_curve_le12 o
    cases o <;>
      (dsimp only [mkSessQueryCodeOfChal, sessBaseTagLenSharp]
       erw [mkSessPrimTagCode_lQ_eq']
       dsimp only [curveOpDomSer]
       erw [sessDomSer_len_eq' w [false] (.curve _) rfl]
       rw [List.length_append]
       dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
         Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
         fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
         spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
         navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
       generalize (sessOpTagBits _).length = tl at htag ⊢
       omega)
  · have htag := sessOpTagBits_spqr_sharp o
    dsimp only [mkSessQueryCodeOfChal]
    split_ifs with ho
    · cases o <;> first
        | exact Bool.noConfusion ho
        | (dsimp only [sessBaseTagLenSharp, sessSpqrTagLenSharp] at htag ⊢
           erw [mkSessPrimTagCode_lQ_eq']
           dsimp only [spqrFlatOpDomSer]
           erw [sessDomSer_len_eq' w [false] (.spqr _) rfl]
           rw [List.length_append]
           dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
             Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
             fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
             spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
             navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
           generalize (sessOpTagBits _).length = tl at htag ⊢
           omega)
    · cases o <;> first
        | exact absurd rfl ho
        | (dsimp only [sessBaseTagLenSharp, sessSpqrTagLenSharp]; omega)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · have htag := sessOpTagBits_samplePt_le8
      dsimp only [mkSessQueryCodeOfChal, sessBaseTagLenSharp]
      erw [mkSessPrimTagCode_lQ_eq']
      dsimp only [samplePtDomSer]
      erw [sessDomSer_len_eq' w [false] .samplePt rfl]
      rw [List.length_append]
      dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
        navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
      omega
  · exact hChal g₀

theorem mkSessQueryCodeOfChal_opCap_clamp_queryLBy_sharp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
    (capOp : SessOp → ℕ) (chalQC : QueryCode I) {chalLen : I.Tag → ℕ}
    (h6 : ∀ g₀, 6 ≤ chalLen g₀) (hChal : ∀ g₀ : I.Tag, chalQC.lQ g₀ + 6 ≤ chalLen g₀) :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (sessBaseTagLenSharp chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (clampQueryCode sessSmallTag (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC))) :=
  QueryLBy.reSampQC _ (QueryLBy.clampQueryCode sessSmallTag (fun g hs => by
    dsimp only [mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap]
    exact flatPrim_lQ_le_sharp hw0 hI _ chalQC hChal g hs) (sessBaseTagLenSharp_ge_6 h6))

theorem mkSessQueryCodeAll_opCap_clamp_queryLBy_sharp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : Computational.Proofs.ReductionDsl.OpQuery.WireBij W I)
    (capOp : SessOp → ℕ) (chalQC : QueryCode I) {chalLen : I.Tag → ℕ}
    (h6 : ∀ g₀, 6 ≤ chalLen g₀) (hChal : ∀ g₀ : I.Tag, chalQC.lQ g₀ + 6 ≤ chalLen g₀) :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      (sessBaseTagLenSharp chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (clampQueryCode sessSmallTag (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC))) :=
  QueryLBy.reSampQC _ (QueryLBy.clampQueryCode sessSmallTag (fun g hs => by
    by_cases hAdd : ∃ hh, g = .inl ⟨.inr .spqrChainAddEpoch, hh⟩
    · rcases hAdd with ⟨hh, rfl⟩
      have htag := sessOpTagBits_spqr_sharp .spqrChainAddEpoch
      have hcod : sLayPtPlainLen ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod
          (.inl ⟨.inr .spqrChainAddEpoch, hh⟩)) = 1205 :=
        spqrChainAddEpoch_cod_plainLen (ℓ := ℓ) (Pt := Pt)
      dsimp only [mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll,
        sessBaseTagLenSharp, sessSpqrTagLenSharp]
      split_ifs with ho
      · exact absurd ho (by decide)
      · erw [mkSessPrimTagCodePt_lQ_eq']
        rw [spqrChainAddEpochDomSer_len_eq, hcod]
        dsimp only [List.length] at htag ⊢
        generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tl at htag ⊢
        omega
    · have hEq : (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).lQ g =
          (mkSessQueryCodeOfChal hI w hw0
            (match Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag g with
             | some o => capOp o | none => 0) chalQC).lQ g := by
        rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀)
        · exact nomatch hh
        · rfl
        · cases o <;> rfl
        · cases o <;> rfl
        · rfl
        · cases o <;> rfl
        · cases o <;> first | exact absurd ⟨hh, rfl⟩ hAdd | rfl
        · rcases s with _ | _ | (_ | _ | _ | _)
          · exact nomatch hh
          · exact nomatch hh
          · exact nomatch hh
          · exact nomatch hh
          · exact nomatch hh
          · rfl
        · rfl
      rw [hEq]
      exact flatPrim_lQ_le_sharp hw0 hI _ chalQC hChal g hs) (sessBaseTagLenSharp_ge_6 h6))

private theorem f8ChalQC_tight35_lQ_le' {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (capTag : SMTag → ℕ) (g₀ : SMTag) :
    (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).lQ g₀ + 6 ≤ f8ChalTagLen g₀ := by
  cases g₀ with
  | tr | ch | dl | ij =>
      dsimp only [f8ChalQC_tight35, f8ChalQC_tight, f8ChalQC_at, fig8SmChalSer, fig8SmChalPrefix,
        f8ChalTagLen]
      rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
      dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
  | cr =>
      dsimp only [f8ChalQC_tight35, f8ChalQC_tight, f8ChalQC_at, fig8SmChalSer, fig8SmChalPrefix,
        f8ChalTagLen]
      rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
      dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length, crPostExpr, exprLen,
        loopBase, foldrBLen]
      omega

private theorem dfChalQC_tight_lQ_le' {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (g₀ : SMTagDF) :
    (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).lQ g₀ + 6 ≤ dfChalTagLen g₀ := by
  cases g₀ with
  | tr | ch | dl | ij | df =>
      dsimp only [dfChalQC_tight, dfChalQC_at, fig8SmDFChalSer, fig8SmDFChalPrefix, dfChalTagLen]
      rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
      dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
  | cr =>
      dsimp only [dfChalQC_tight, dfChalQC_at, fig8SmDFChalSer, fig8SmDFChalPrefix, dfChalTagLen]
      rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
      dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length, crPostExpr, exprLen,
        loopBase, foldrBLen]
      omega

theorem ckaSessQueryCode_opCap_clamp_queryLBy_sharp {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))
      (sessBaseTagLenSharp (fun _ => 1100))
      (reSampQC
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capChal))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy_sharp hw0 _ capOp _ (fun _ => by omega) fun g₀ => by
    cases g₀ <;>
      (dsimp only [mkNativeChalQueryCode, ckaChalSer, ckaChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
       dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

theorem prngSessQueryCode_opCap_clamp_queryLBy_sharp {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (capOp : SessOp → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))
      (sessBaseTagLenSharp (fun _ => 1100))
      (reSampQC
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capChal))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy_sharp hw0 _ capOp _ (fun _ => by omega) fun g₀ => by
    cases g₀ <;>
      (dsimp only [mkNativeChalQueryCode, prngChalSer, prngChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
       dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

theorem fsSessQueryCode_opCap_clamp_queryLBy_sharp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      (sessBaseTagLenSharp (fun _ => 1100))
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy_sharp hw0 _ capOp _ (fun _ => by omega) fun g₀ => by
    cases g₀ <;>
      (dsimp only [fsChalQC_tight, fsChalQC_at, mkNativeChalQueryCodeCap_at, fsaeadHeaderChalSer,
         fsaeadChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
       dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

theorem f8SessQueryCode_opCap_clamp_queryLBy_sharp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (sessBaseTagLenSharp f8ChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy_sharp hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (f8ChalQC_tight35_lQ_le' hw0 capTag)

theorem dfSessQueryCode_opCap_clamp_queryLBy_sharp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      (sessBaseTagLenSharp dfChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy_sharp hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (dfChalQC_tight_lQ_le' hw0 capTag)

theorem f8SessQueryCodeAll_opCap_clamp_queryLBy_sharp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (sessBaseTagLenSharp f8ChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeAll_opCap_clamp_queryLBy_sharp hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (f8ChalQC_tight35_lQ_le' hw0 capTag)

theorem dfSessQueryCodeAll_opCap_clamp_queryLBy_sharp {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      (sessBaseTagLenSharp dfChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeAll_opCap_clamp_queryLBy_sharp hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (dfChalQC_tight_lQ_le' hw0 capTag)

end SharpQueryLBy

/-! ## §2. Sharp Macro-Length & Op-Width Caps (`sharpEW` / `sharpCW` / `fig8EW` / `fig8CW`) -/

section SharpWeights

/-- Sharp pure-op macro length cap: only `.bytesLit 66 _` needs the `348` `.lIds66` padding. -/
@[expose] def sharpPureOpMacroLDyn : AtomicPureOp → ℕ
  | .bytesLit 66 _ => 348
  | o => pureOpLenTight o + 12

/-- Sharp pure-op wide-bit cap: only `.bytesLit 66 _` needs the `21100` `.lIds66` padding. -/
@[expose] def sharpPureOpWCap : AtomicPureOp → ℕ
  | .bytesLit 66 _ => 21100
  | o => pureOpWTight 999999 o

/-- Sharp per-operator macro length cap on `atomicSessionOps`. -/
@[expose] def sharpOpMacroLDyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ
  | .inl (.inl (.inl (.inl p))) => sharpPureOpMacroLDyn p
  | .inl (.inl (.inl (.inr (.inl _)))) => 224
  | .inl (.inl (.inl (.inr (.inr o)))) => sessSymTagLenSharp o + 24
  | .inl (.inl (.inr o)) => sessGrpTagLenSharp o + 24
  | .inl (.inr (.inl _)) => 274
  | .inl (.inr (.inr _)) => 324
  | .inr o => sessSpqrTagLenSharp o + 24

/-- Sharp per-operator wide-bit cap on `atomicSessionOps`. -/
@[expose] def sharpOpWCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ
  | .inl (.inl (.inl (.inl p))) => sharpPureOpWCap p
  | _ => 0

/-- Sharp per-sampler macro length cap on `atomicSamplers ℓ Pt` (`212` on `.base .pt`, `87` on coins). -/
@[expose] def sharpSampM {ℓ : ℕ} {Pt : Type} [SampleableType Pt] :
    (atomicSamplers ℓ Pt).Samp → ℕ
  | .base .pt => 212
  | _ => 87

/-- Shorthand sharp `eWeight` for `atomicSessionOps`. -/
@[expose, reducible] def sharpEW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : ℕ :=
  eWeight sharpOpMacroLDyn sharpOpWCap e

/-- Shorthand sharp `cWeight` for `atomicSessionOps`. -/
@[expose, reducible] def sharpCW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t) : ℕ :=
  cWeight sharpOpMacroLDyn sharpOpWCap sW qW c

/-- Sharp per-operator macro length cap on `atomicFig8Ops`. -/
@[expose] def fig8SharpOpMacroLDyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → ℕ
  | .inl (.inl p) => sharpPureOpMacroLDyn p
  | .inl (.inr (.inl _)) => 224
  | .inl (.inr (.inr o)) => sessSymTagLenSharp o + 24
  | .inr o => sessGrpTagLenSharp o + 24

/-- Sharp per-operator wide-bit cap on `atomicFig8Ops`. -/
@[expose] def fig8SharpOpWCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → ℕ
  | .inl (.inl p) => sharpPureOpWCap p
  | _ => 0

/-- Shorthand sharp `eWeight` for `atomicFig8Ops`. -/
@[expose, reducible] def fig8EW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) : ℕ :=
  eWeight fig8SharpOpMacroLDyn fig8SharpOpWCap e

/-- Shorthand sharp `cWeight` for `atomicFig8Ops`. -/
@[expose, reducible] def fig8CW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t) : ℕ :=
  cWeight fig8SharpOpMacroLDyn fig8SharpOpWCap sW qW c

theorem pureOpLenTight_add12_le_sharp (p : AtomicPureOp) :
    pureOpLenTight p + 12 ≤ sharpPureOpMacroLDyn p := by
  cases p with
  | bytesLit w v =>
      dsimp only [sharpPureOpMacroLDyn]
      split
      · dsimp only [pureOpLenTight,
          Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · exact le_rfl
  | _ => exact le_rfl

theorem pureOpWTight_le_sharp {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (p : AtomicPureOp) :
    pureOpWTight ℓ p ≤ sharpPureOpWCap p := by
  cases p with
  | bytesLit w v =>
      dsimp only [sharpPureOpWCap]
      split
      · dsimp only [pureOpWTight]; omega
      · dsimp only [pureOpWTight]; omega
  | _ => dsimp only [sharpPureOpWCap, pureOpWTight, AtomicPureOp.cost]; omega

theorem sessOpWTight_le_sharp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hℓ : ℓ < 10 ^ 6) (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    sessOpWTight ℓ o ≤ sharpOpWCap o := by
  rcases o with ((((p | _) | _) | _) | _)
  · exact pureOpWTight_le_sharp hℓ p
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

theorem sharpPureOpMacroLDyn_le (p : AtomicPureOp) :
    sharpPureOpMacroLDyn p ≤ pureOpMacroLDyn p := by
  cases p with
  | bytesLit w v =>
      dsimp only [sharpPureOpMacroLDyn, pureOpMacroLDyn]
      split
      · exact le_rfl
      · dsimp only [pureOpLenTight,
          Computational.Proofs.WordRAM.Session.TightAdviceCore.isCompMFTbl0Op]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | _ => exact le_rfl

theorem sharpPureOpWCap_le (p : AtomicPureOp) :
    sharpPureOpWCap p ≤ pureOpWCap p := by
  cases p with
  | bytesLit w v =>
      dsimp only [sharpPureOpWCap, pureOpWCap]
      split
      · exact le_rfl
      · dsimp only [pureOpWTight]; omega
  | _ => exact le_rfl

theorem sharpOpMacroLDyn_le_sessOpMacroLDyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    sharpOpMacroLDyn o ≤ sessOpMacroLDyn o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · exact sharpPureOpMacroLDyn_le p
  · dsimp only [sharpOpMacroLDyn, sessOpMacroLDyn]; omega
  · cases o <;> (dsimp only [sharpOpMacroLDyn, sessOpMacroLDyn, sessSymTagLenSharp]; (try split_ifs) <;> omega)
  · cases o <;> (dsimp only [sharpOpMacroLDyn, sessOpMacroLDyn, sessGrpTagLenSharp]; omega)
  · dsimp only [sharpOpMacroLDyn, sessOpMacroLDyn]; omega
  · dsimp only [sharpOpMacroLDyn, sessOpMacroLDyn]; omega
  · cases o <;> (dsimp only [sharpOpMacroLDyn, sessOpMacroLDyn, sessSpqrTagLenSharp]; omega)

theorem sharpOpWCap_le_sessOpWCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    sharpOpWCap o ≤ sessOpWCap o := by
  rcases o with ((((p | _) | _) | _) | _)
  · exact sharpPureOpWCap_le p
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

theorem sharpSampM_le_sessSampM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    (s : (atomicSamplers ℓ Pt).Samp) :
    sharpSampM s ≤ sessSampM s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;> (dsimp only [sharpSampM, sessSampM]; omega)

/-- Transfer any `sessEW` upper bound from `TightAdviceWeight` directly to `sharpEW`. -/
theorem sharpEW_le_sessEW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    sharpEW e ≤ sessEW e :=
  eWeight_mono sharpOpMacroLDyn_le_sessOpMacroLDyn sharpOpWCap_le_sessOpWCap e

/-- Transfer any `sessCW` upper bound from `TightAdviceWeight` directly to `sharpCW`. -/
theorem sharpCW_le_sessCW {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t) :
    sharpCW sW qW c ≤ sessCW sW qW c :=
  cWeight_mono sharpOpMacroLDyn_le_sessOpMacroLDyn sharpOpWCap_le_sessOpWCap
    (fun _ => le_rfl) (fun _ => le_rfl) c

theorem liftOpMacroL_sessBase_sharp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (qChal : I.Tag → ℕ)
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL (sessTblL ℓ Pt W C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => sessBaseTagLenSharp qChal (.inl g)) o ≤
      sharpOpMacroLDyn o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · exact pureOpLenTight_add12_le_sharp p
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem liftSampMacroL_ptStbl_sharp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (qChal : I.Tag → ℕ)
    (s : (withAtomicSmp I).smp.Samp) :
    liftSampMacroL (ptStbl ℓ Pt W I) 75
        (fun s' => sessBaseTagLenSharp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) qChal (.inr (.inl s'))) s ≤
      sharpSampM s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

/-! ### Wrapper `sharpEW` simp lemmas -/

section SharpSimp

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

@[simp] theorem sharpEW_sessPureOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + (434 * sharpPureOpMacroLDyn o + sharpPureOpWCap o) :=
  eWeight_op sharpOpMacroLDyn sharpOpWCap (.inl (.inl (.inl (.inl o)))) a

@[simp] theorem sharpEW_sessPtEncOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtEncOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtEncOps ℓ encT).dom o)) :
    eWeight sharpOpMacroLDyn sharpOpWCap
      (sessPtEncOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * 224 := by
  cases o
  exact (eWeight_op sharpOpMacroLDyn sharpOpWCap (.inl (.inl (.inl (.inr (.inl _))))) a).trans
    (congrArg (eWeight sharpOpMacroLDyn sharpOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sharpEW_sessSymOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicSymOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sessSymOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * (sessSymTagLenSharp o + 24) :=
  (eWeight_op sharpOpMacroLDyn sharpOpWCap (.inl (.inl (.inl (.inr (.inr o))))) a).trans
    (congrArg (eWeight sharpOpMacroLDyn sharpOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sharpEW_sessGroupOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicGroupOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sessGroupOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * (sessGrpTagLenSharp o + 24) :=
  (eWeight_op sharpOpMacroLDyn sharpOpWCap (.inl (.inl (.inr o))) a).trans
    (congrArg (eWeight sharpOpMacroLDyn sharpOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sharpEW_sessPtDecOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtDecOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtDecOps ℓ decT).dom o)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sessPtDecOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * 274 := by
  cases o
  exact (eWeight_op sharpOpMacroLDyn sharpOpWCap (.inl (.inr (.inl _))) a).trans
    (congrArg (eWeight sharpOpMacroLDyn sharpOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sharpEW_sessCurveOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicCurveCheckOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sessCurveOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * 324 :=
  (eWeight_op sharpOpMacroLDyn sharpOpWCap (.inl (.inr (.inr o))) a).trans
    (congrArg (eWeight sharpOpMacroLDyn sharpOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sharpEW_sessSpqrKemOp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicSpqrKemOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sessSpqrKemOp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * (sessSpqrTagLenSharp o + 24) :=
  (eWeight_op sharpOpMacroLDyn sharpOpWCap (.inr o) a).trans
    (congrArg (eWeight sharpOpMacroLDyn sharpOpWCap a + ·) (Nat.add_zero _))

@[simp] theorem sharpEW_sOpPure {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sOpPure (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + (434 * sharpPureOpMacroLDyn o + sharpPureOpWCap o) :=
  sharpEW_sessPureOp o a

@[simp] theorem sharpEW_sOpPtEnc {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtEncOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtEncOps ℓ encT).dom o)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sOpPtEnc (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * 224 :=
  sharpEW_sessPtEncOp o a

@[simp] theorem sharpEW_sOpSym {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicSymOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sOpSym (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * (sessSymTagLenSharp o + 24) :=
  sharpEW_sessSymOp o a

@[simp] theorem sharpEW_sOpGrp {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicGroupOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sOpGrp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * (sessGrpTagLenSharp o + 24) :=
  sharpEW_sessGroupOp o a

@[simp] theorem sharpEW_sOpPtDec {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : ReductionDsl.AtomicPtDecOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicPtDecOps ℓ decT).dom o)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sOpPtDec (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * 274 :=
  sharpEW_sessPtDecOp o a

@[simp] theorem sharpEW_sOpCurve {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicCurveCheckOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      ((ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom o)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sOpCurve (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * 324 :=
  sharpEW_sessCurveOp o a

@[simp] theorem sharpEW_sOpSpqr {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicSpqrKemOp)
    (a : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (o.dom ℓ Pt)) :
    eWeight sharpOpMacroLDyn sharpOpWCap (sOpSpqr (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o a) =
      eWeight sharpOpMacroLDyn sharpOpWCap a + 434 * (sessSpqrTagLenSharp o + 24) :=
  sharpEW_sessSpqrKemOp o a

theorem macroExprLen_liftFig8Expr_eq :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      macroExprLen sharpOpMacroLDyn (liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e) =
      macroExprLen fig8SharpOpMacroLDyn e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl (Sum.inl p)) a =>
      congrArg (· + sharpPureOpMacroLDyn p) (macroExprLen_liftFig8Expr_eq a)
  | _, _, .op (Sum.inl (Sum.inr (Sum.inl _))) a =>
      congrArg (· + 224) (macroExprLen_liftFig8Expr_eq a)
  | _, _, .op (Sum.inl (Sum.inr (Sum.inr o))) a =>
      congrArg (· + (sessSymTagLenSharp o + 24)) (macroExprLen_liftFig8Expr_eq a)
  | _, _, .op (Sum.inr o) a =>
      congrArg (· + (sessGrpTagLenSharp o + 24)) (macroExprLen_liftFig8Expr_eq a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      dsimp only [liftFig8Expr, macroExprLen]; rw [macroExprLen_liftFig8Expr_eq a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftFig8Expr, macroExprLen]
      rw [macroExprLen_liftFig8Expr_eq a, macroExprLen_liftFig8Expr_eq b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftFig8Expr, macroExprLen]
      rw [macroExprLen_liftFig8Expr_eq a, macroExprLen_liftFig8Expr_eq b, macroExprLen_liftFig8Expr_eq c]

theorem exprOpW_liftFig8Expr_eq :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      exprOpW sharpOpWCap (liftFig8Expr (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) e) =
      exprOpW fig8SharpOpWCap e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl (Sum.inl p)) a =>
      congrArg (sharpPureOpWCap p + ·) (exprOpW_liftFig8Expr_eq a)
  | _, _, .op (Sum.inl (Sum.inr (Sum.inl _))) a =>
      congrArg (0 + ·) (exprOpW_liftFig8Expr_eq a)
  | _, _, .op (Sum.inl (Sum.inr (Sum.inr _))) a =>
      congrArg (0 + ·) (exprOpW_liftFig8Expr_eq a)
  | _, _, .op (Sum.inr _) a =>
      congrArg (0 + ·) (exprOpW_liftFig8Expr_eq a)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpW_liftFig8Expr_eq a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftFig8Expr, exprOpW]
      rw [exprOpW_liftFig8Expr_eq a, exprOpW_liftFig8Expr_eq b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftFig8Expr, exprOpW]
      rw [exprOpW_liftFig8Expr_eq a, exprOpW_liftFig8Expr_eq b, exprOpW_liftFig8Expr_eq c]

theorem sharpEW_liftFig8Expr_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    sharpEW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (liftFig8Expr e) = fig8EW e := by
  dsimp only [sharpEW, fig8EW, eWeight]
  rw [macroExprLen_liftFig8Expr_eq, exprOpW_liftFig8Expr_eq]

end SharpSimp

end SharpWeights

/-! ## §3. Exact `1×` `elimDyn` → `instDyn` Sharp Weight Transfer -/

section SharpElimDynTransfer

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "PL" => pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam

omit [SampleableType Pt] in
theorem liftExprLen_elimDynExpr_le_sharp_instDyn {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (qL_op : {o : (AOps).Op // (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = true} → ℕ)
    (hqOp : ∀ o, liftOpMacroL (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight qL_op o ≤
      sharpOpMacroLDyn o)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps AOps) Γ t),
      liftExprLen (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight qL_op
          (elimDynExpr PL e) ≤
        macroExprLen sharpOpMacroLDyn (instDynExpr PL idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op (Sum.inl o) a => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      have hop := hqOp o
      have h1 := liftExprLen_le_macroExprLen (sessTbl ℓ Pt pe C K Dh encPt encT decT lam)
        sessOpLenTight qL_op (.op o (elimDynExpr PL a))
      dsimp only [elimDynExpr, instDynExpr, macroExprLen] at h1 ⊢
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.op o (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have h2 := tightExprLen_le_macroExprLen_of_qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam)
          sessOpLenTight qL_op (.op o (elimDynExpr PL a)) hq
        have hnot : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = false := by
          dsimp only [qFree] at hq
          cases h : sessTbl ℓ Pt pe C K Dh encPt encT decT lam o <;> simp_all
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := by
          dsimp only [qFree] at hq
          cases h : sessTbl ℓ Pt pe C K Dh encPt encT decT lam o <;> simp_all
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, liftOpMacroL] at h2 hop ⊢
        simp only [hnot, Bool.false_eq_true, ↓reduceDIte] at hop
        omega
      | false =>
        dsimp only [liftExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]
        dsimp only [liftOpMacroL] at hop
        by_cases h : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = true
        · simp only [h, ↓reduceDIte] at hop ⊢; omega
        · have hf : (sessTbl ℓ Pt pe C K Dh encPt encT decT lam o).isSome = false :=
            Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ↓reduceDIte] at hop ⊢; omega
  | Γ, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      refine le_trans (le_of_eq (Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftExprLen_letE _ _ _ _ _)) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right iha _) 6) ?_
      rw [Nat.add_assoc]
      cases isB <;>
        (dsimp only [pureOpLiftSession, macroExprLen]
         rw [Nat.add_assoc]
         exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _)
  | Γ, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      refine le_trans (le_of_eq (Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftExprLen_letE _ _ _ _ _)) ?_
      refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right iha _) 6) ?_
      rw [Nat.add_assoc]
      cases odd <;>
        (dsimp only [pureOpLiftSession, macroExprLen]
         exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _)
  | _, _, .mulK k a => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.mulK k (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .divK k a => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.divK k (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .modK k a => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      dsimp only [elimDynExpr, instDynExpr]
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (.modK k (elimDynExpr PL a)) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [liftExprLen, macroExprLen]
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL _) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        have hqa : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL a) = true := hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        dsimp only [elimDynExpr, instDynExpr, tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [elimDynExpr, instDynExpr, liftExprLen, macroExprLen] at hq ⊢
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      have ihb := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB b
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL _) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hq
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqb] at ihb
        dsimp only [elimDynExpr, instDynExpr, tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [elimDynExpr, instDynExpr, liftExprLen, macroExprLen] at hq ⊢
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB a
      have ihb := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB b
      have ihc := liftExprLen_elimDynExpr_le_sharp_instDyn pe qL_op hqOp idA idB c
      cases hq : qFree (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) (elimDynExpr PL _) with
      | true =>
        rw [liftExprLen_of_qFree _ _ _ _ hq]
        obtain ⟨hqab, hqc⟩ := Bool.and_eq_true_iff.mp hq
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hqab
        rw [liftExprLen_of_qFree _ _ _ _ hqa] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqb] at ihb
        rw [liftExprLen_of_qFree _ _ _ _ hqc] at ihc
        dsimp only [elimDynExpr, instDynExpr, tightExprLen, macroExprLen]; omega
      | false =>
        dsimp only [elimDynExpr, instDynExpr, liftExprLen, macroExprLen] at hq ⊢
        simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega

omit [SampleableType Pt] in
theorem liftCompLen_elimDynComp_le_sharp_instDyn {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (stbl : SampQTbl I T') (sL : ℕ)
    (qL : (withOpQ I E (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl).Tag → ℕ)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    (hqOp : ∀ o, liftOpMacroL (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => qL (.inl g)) o ≤ sharpOpMacroLDyn o)
    (hsW : ∀ s, liftSampMacroL stbl sL (fun s' => qL (.inr (.inl s'))) s ≤ sW s)
    (hqW : ∀ g, liftQueryMacroL (fun g' => qL (.inr (.inr g'))) g ≤ qW g)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps AOps) I Γ t),
      liftCompLen I E (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) stbl sessOpLenTight sL qL
          (elimDynComp PL c) ≤
        macroCompLen sharpOpMacroLDyn sW qW (instDynComp PL idA idB c)
  | _, _, .ret e => liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB e
  | _, _, .bind c k => by
      have hc := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB c
      have hk := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB k
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB b
      have hc := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB c
      have hd := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB d
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .sample s e => by
      have he := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB e
      have hs := hsW s
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen, liftSampMacroL] at hs ⊢
      by_cases h : (stbl s).isSome = true
      · simp only [h, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
      · have hf : (stbl s).isSome = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceDIte] at hs ⊢; split_ifs <;> omega
  | _, _, .query g e => by
      have he := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB e
      have hg := hqW g
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen, liftQueryMacroL] at hg ⊢
      split_ifs <;> omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB e
      have hb := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB b
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB l
      have hp := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB p
      have hmk := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB mk
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega
  | _, _, .foldM _ l z f => by
      have hl := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB l
      have hz := liftExprLen_elimDynExpr_le_sharp_instDyn pe _ hqOp idA idB z
      have hf := liftCompLen_elimDynComp_le_sharp_instDyn I E pe stbl sL qL sW qW hqOp hsW hqW idA idB f
      dsimp only [elimDynComp, instDynComp, liftCompLen, macroCompLen]; split_ifs <;> omega

omit [SampleableType Pt] in
theorem exprOpW_elimDynExpr_le_sharp_instDyn (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps AOps) Γ t),
      exprOpW sharpOpWCap (elimDynExpr PL e) ≤ exprOpW sharpOpWCap (instDynExpr PL idA idB e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op (Sum.inl _) a => Nat.add_le_add_left (exprOpW_elimDynExpr_le_sharp_instDyn idA idB a) _
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := exprOpW_elimDynExpr_le_sharp_instDyn idA idB a
      cases isB <;>
        exact (Nat.add_le_add_right iha _).trans
          ((Nat.add_zero _).le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := exprOpW_elimDynExpr_le_sharp_instDyn idA idB a
      cases odd <;>
        exact (Nat.add_le_add_right iha _).trans
          ((Nat.add_comm _ _).le.trans (Nat.add_le_add_right (Nat.le_of_ble_eq_true rfl) _))
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpW_elimDynExpr_le_sharp_instDyn idA idB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b =>
      Nat.add_le_add (exprOpW_elimDynExpr_le_sharp_instDyn idA idB a)
        (exprOpW_elimDynExpr_le_sharp_instDyn idA idB b)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_sharp_instDyn idA idB a)
          (exprOpW_elimDynExpr_le_sharp_instDyn idA idB b))
        (exprOpW_elimDynExpr_le_sharp_instDyn idA idB c)

omit [SampleableType Pt] in
theorem compOpW_elimDynComp_le_sharp_instDyn {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps AOps) I Γ t),
      compOpW sharpOpWCap (elimDynComp PL c) ≤ compOpW sharpOpWCap (instDynComp PL idA idB c)
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_elimDynExpr_le_sharp_instDyn idA idB e
  | _, _, .bind c k =>
      Nat.add_le_add (compOpW_elimDynComp_le_sharp_instDyn idA idB c)
        (compOpW_elimDynComp_le_sharp_instDyn idA idB k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_sharp_instDyn idA idB b)
          (compOpW_elimDynComp_le_sharp_instDyn idA idB c))
        (compOpW_elimDynComp_le_sharp_instDyn idA idB d)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      Nat.add_le_add (exprOpW_elimDynExpr_le_sharp_instDyn idA idB e)
        (compOpW_elimDynComp_le_sharp_instDyn idA idB b)
  | _, _, .consumeFirstM _ l p mk =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_sharp_instDyn idA idB l)
          (compOpW_elimDynComp_le_sharp_instDyn idA idB p))
        (exprOpW_elimDynExpr_le_sharp_instDyn idA idB mk)
  | _, _, .foldM _ l z f =>
      Nat.add_le_add
        (Nat.add_le_add (exprOpW_elimDynExpr_le_sharp_instDyn idA idB l)
          (exprOpW_elimDynExpr_le_sharp_instDyn idA idB z))
        (compOpW_elimDynComp_le_sharp_instDyn idA idB f)

/-- Transfer `elimDynRed` lifted length + op-width to `sharpCW` of `instDynRed` (using
`sessBaseTagLenSharp` and `sharpSampM`). -/
theorem elimDynRed_sessBase_sharpWeight_le {ιW : Type} {W : OracleSpec ιW}
    {κ : Type} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (hℓ : ℓ < 10 ^ 6)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (chalLen : I.Tag → ℕ) (qW : (withAtomicSmp I).Tag → ℕ)
    (hqW : ∀ g : (withAtomicSmp I).Tag, chalLen g + 24 ≤ qW g)
    (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps AOps) (withAtomicSmp I) G Cd rIn aIn aOut out) :
    let R := elimDynRed PL R_ext
    let R_inst := instDynRed PL idA idB R_ext
    434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.finish) +
      (compOpW (sessOpWTight ℓ) R.init + compOpW (sessOpWTight ℓ) R.handle +
        compOpW (sessOpWTight ℓ) R.finish) ≤
      sharpCW sharpSampM qW R_inst.init + sharpCW sharpSampM qW R_inst.handle +
        sharpCW sharpSampM qW R_inst.finish + 200000 := by
  intro R R_inst
  have hOpL := liftOpMacroL_sessBase_sharp_le (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) chalLen
  have hSmp := liftSampMacroL_ptStbl_sharp_le (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) chalLen
  have hQ : ∀ g, liftQueryMacroL
      (fun g' => sessBaseTagLenSharp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) chalLen (.inr (.inr g'))) g ≤ qW g :=
    fun g => by dsimp only [liftQueryMacroL, sessBaseTagLenSharp]; have := hqW g; omega
  have hLI := liftCompLen_elimDynComp_le_sharp_instDyn (withAtomicSmp I)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W) (TEmbed.primL (sessPrimSpec ℓ Pt) W) (ptStbl ℓ Pt W I)
    75 (sessBaseTagLenSharp chalLen) sharpSampM qW hOpL hSmp hQ idA idB R_ext.init
  have hLH := liftCompLen_elimDynComp_le_sharp_instDyn (withAtomicSmp I)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W) (TEmbed.primL (sessPrimSpec ℓ Pt) W) (ptStbl ℓ Pt W I)
    75 (sessBaseTagLenSharp chalLen) sharpSampM qW hOpL hSmp hQ idA idB R_ext.handle
  have hLF := liftCompLen_elimDynComp_le_sharp_instDyn (withAtomicSmp I)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W) (TEmbed.primL (sessPrimSpec ℓ Pt) W) (ptStbl ℓ Pt W I)
    75 (sessBaseTagLenSharp chalLen) sharpSampM qW hOpL hSmp hQ idA idB R_ext.finish
  have hWI := (compOpW_mono (sessOpWTight_le_sharp hℓ) (elimDynComp PL R_ext.init)).trans
    (compOpW_elimDynComp_le_sharp_instDyn idA idB R_ext.init)
  have hWH := (compOpW_mono (sessOpWTight_le_sharp hℓ) (elimDynComp PL R_ext.handle)).trans
    (compOpW_elimDynComp_le_sharp_instDyn idA idB R_ext.handle)
  have hWF := (compOpW_mono (sessOpWTight_le_sharp hℓ) (elimDynComp PL R_ext.finish)).trans
    (compOpW_elimDynComp_le_sharp_instDyn idA idB R_ext.finish)
  have hI0 : liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.init ≤
      macroCompLen sharpOpMacroLDyn sharpSampM qW R_inst.init + 150 := by
    dsimp only [R, R_inst, elimDynRed, instDynRed, liftCompLen, liftExprLen, tightExprLen,
      qFree, sessTblL, Expr.v0, Expr.v1, Expr.v2]
    rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftCompLen_renameM]
    simp only [Bool.and_true, ↓reduceIte]
    omega
  have hH0 : liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.handle ≤
      macroCompLen sharpOpMacroLDyn sharpSampM qW R_inst.handle + 150 := by
    dsimp only [R, R_inst, elimDynRed, instDynRed, liftCompLen, liftExprLen, tightExprLen,
      qFree, sessTblL, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftCompLen_renameM]
    simp only [Bool.and_true, ↓reduceIte]
    omega
  have hF0 : liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      sessOpLenTight 75 (sessBaseTagLenSharp chalLen) R.finish ≤
      macroCompLen sharpOpMacroLDyn sharpSampM qW R_inst.finish + 150 := by
    dsimp only [R, R_inst, elimDynRed, instDynRed, liftCompLen, liftExprLen, tightExprLen,
      qFree, sessTblL, Expr.v0, Expr.v1, Expr.v2]
    rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftCompLen_renameM]
    simp only [↓reduceIte]
    omega
  have hWI0 : compOpW (sessOpWTight ℓ) R.init ≤ compOpW sharpOpWCap R_inst.init := by
    dsimp only [R, R_inst, elimDynRed, instDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2]
    rw [Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_renameM]
    omega
  have hWH0 : compOpW (sessOpWTight ℓ) R.handle ≤ compOpW sharpOpWCap R_inst.handle := by
    dsimp only [R, R_inst, elimDynRed, instDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2,
      Expr.v3]
    rw [Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_renameM]
    omega
  have hWF0 : compOpW (sessOpWTight ℓ) R.finish ≤ compOpW sharpOpWCap R_inst.finish := by
    dsimp only [R, R_inst, elimDynRed, instDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2]
    rw [Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_renameM]
    omega
  dsimp only [sharpCW, cWeight]
  omega

end SharpElimDynTransfer

end Computational.Proofs.WordRAM.Session.TightAdviceSharp
