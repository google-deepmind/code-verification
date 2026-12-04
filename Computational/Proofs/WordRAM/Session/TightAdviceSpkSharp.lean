/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode appears in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt  -- proof-setup: allow-public-import sessBaseIface / sessCoinBaseIface / sessTblC / ptStbl / ptStblC / withAtomicSmp appear in exported sharp QueryLBy and liftOpMacroL theorems
public import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps  -- proof-setup: allow-public-import coinSmallTag / ptSmallTag appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit  -- proof-setup: allow-public-import ptEqTagBase? / ptEqTagCoin? appear in exported tag lower bounds
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight / sessCoinBaseQueryCodeTight appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceCore  -- proof-setup: allow-public-import QueryLBy / sessOpLenTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceSharp  -- proof-setup: allow-public-import sharpOpMacroLDyn / sharpOpWCap / sharpSampM / sess*TagLenSharp appear in exported definitions and theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceWeight  -- proof-setup: allow-public-import liftOpMacroL / liftSampMacroL appear in exported definitions and theorems
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.SessCapTagEntry

/-!
# Sharp SPK Query-Code `QueryLBy` Engine (`TightAdviceSpkSharp`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Per-op sharp `QueryLBy` (`sessPtTagLenSharp`, `sessCoinTagLenSharp`) for
`sessBasePtPrfQueryCodeTight` (`spkLeakRed`, `hop2PrfRedK`) and `sessCoinBaseQueryCodeTight`
(`hop2PrgRedK`), aligned with `TightAdviceSharp.sharpOpMacroLDyn`.
(Manual E2E / SPQR / DR / KemFail AST weight & `compLitW` lemmas were retired in favor of
`Compile.Auto.AstTactic` (`auto_ast`).)
-/

public section

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec natToBits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicPureOp AtomicSpqrKemOp AtomicSymOp Comp
  Expr Iface Ops PtT Sig Ty UniformSamplerTag Var atomicSamplers atomicSessionOps atomicSig bits
  coinOnlyIface extractPtPrfBaseIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceSpkSharp

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb primEmbR)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum curveTbl fig8Tbl fsTbl
  grpTbl ptDecTbl ptEncTbl sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer extractPtPrfChalSer
  grpOpDomSer ptDecDomSer ptEncDomSer regQ_ge13 samplePtDomSer sessOpTagBits sessOpTagBits_eq
  spqrFlatOpDomSer symOpDomSer)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  navLen navStepsLen prefixedFlatSer_len_eq sLayPtPlainLen)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (ptStbl ptStblC sessBaseIface
  sessCoinBaseIface sessCoinPtIface sessPtIface sessTblC withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (mkCapTagEntry_lQ sessDomSer_len_eq'
  sessOpTagBits_len_le_of_small spqrChainAddEpochDomSer_len_eq spqrChainAddEpoch_cod_plainLen)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag ptSmallTag)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (ptEqTagBase? ptEqTagCoin?)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfQueryCodeTight
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (QueryLBy pureOpLenTight pureOpWTight
  sessOpLenTight)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (pureOpLenTight_add12_le_sharp
  sessGrpTagLenSharp sessSpqrTagLenSharp sessSymTagLenSharp sharpOpMacroLDyn
  sharpOpWCap sharpPureOpMacroLDyn sharpPureOpWCap sharpSampM)
open Computational.Proofs.WordRAM.Session.TightAdviceWeight (liftOpMacroL liftSampMacroL)

/-! ## §1. Sharp SPK Per-Tag `QueryLBy` (`sessPtTagLenSharp` & `sessCoinTagLenSharp`) -/

section SharpSpkQueryLBy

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

/-- Sharp per-tag query-code length bound on `LiftCompileSessPt.sessBaseIface` for `PtPrfG Pt`. -/
@[expose] def sessPtTagLenSharp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inl _)))), _⟩ => 200
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => sessSymTagLenSharp o
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => sessGrpTagLenSharp o
  | .inl ⟨.inl (.inr (.inl _)), _⟩ => 250
  | .inl ⟨.inl (.inr (.inr _)), _⟩ => 300
  | .inl ⟨.inr o, _⟩ => sessSpqrTagLenSharp o
  | .inr (.inl _) => 200
  | .inr (.inr _) => 250
  | _ => 1100

/-- Sharp per-tag query-code length bound on `LiftCompileSessPt.sessCoinBaseIface`. -/
@[expose] def sessCoinTagLenSharp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag → ℕ
  | .inl ⟨.inl (.inl (.inl (.inr (.inl _)))), _⟩ => 200
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => sessSymTagLenSharp o
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => sessGrpTagLenSharp o
  | .inl ⟨.inl (.inr (.inl _)), _⟩ => 250
  | .inl ⟨.inl (.inr (.inr _)), _⟩ => 300
  | .inl ⟨.inr o, _⟩ => sessSpqrTagLenSharp o
  | .inr (.inl _) => 200
  | .inr (.inr g₀) => g₀.elim
  | _ => 1100

private theorem sessPtTagLenSharp_ge_6 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag) :
    6 ≤ sessPtTagLenSharp g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
  · exact nomatch h
  · dsimp only [sessPtTagLenSharp]; omega
  · cases o <;> (dsimp only [sessPtTagLenSharp, sessSymTagLenSharp]; (try split_ifs) <;> omega)
  · cases o <;> (dsimp only [sessPtTagLenSharp, sessGrpTagLenSharp]; omega)
  · dsimp only [sessPtTagLenSharp]; omega
  · dsimp only [sessPtTagLenSharp]; omega
  · cases o <;> (dsimp only [sessPtTagLenSharp, sessSpqrTagLenSharp]; omega)
  · dsimp only [sessPtTagLenSharp]; omega
  · dsimp only [sessPtTagLenSharp]; omega

private theorem sessCoinTagLenSharp_ge_6 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) :
    6 ≤ sessCoinTagLenSharp g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · dsimp only [sessCoinTagLenSharp]; omega
  · cases o <;> (dsimp only [sessCoinTagLenSharp, sessSymTagLenSharp]; (try split_ifs) <;> omega)
  · cases o <;> (dsimp only [sessCoinTagLenSharp, sessGrpTagLenSharp]; omega)
  · dsimp only [sessCoinTagLenSharp]; omega
  · dsimp only [sessCoinTagLenSharp]; omega
  · cases o <;> (dsimp only [sessCoinTagLenSharp, sessSpqrTagLenSharp]; omega)
  · dsimp only [sessCoinTagLenSharp]; omega
  · exact nomatch g₀

theorem sessBasePtPrfQueryCodeTight_clamp_queryLBy_sharp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy sessPtTagLenSharp (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  QueryLBy.clampQueryCode ptSmallTag (fun g hs => by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
    · exact nomatch h
    · have htag := sessOpTagBits_ptEnc_le6
      dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp]
      erw [mkCapTagEntry_lQ]; dsimp only [ptEncDomSer]
      erw [sessDomSer_len_eq' w [false] .ptEnc rfl]; rw [List.length_append]
      dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
        ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
        sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
        Append.append, List.append, List.length]
      omega
    · by_cases hH : ∃ w_tag, o = .hmacSha256Op w_tag
      · rcases hH with ⟨w_tag, rfl⟩
        by_cases hw1024 : w_tag.val < 1024
        · have htag := sessOpTagBits_hmac_small w_tag hw1024
          dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp, sessSymTagLenSharp]
          simp only [hw1024, ↓reduceIte]
          erw [mkCapTagEntry_lQ]; dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [false] (.sym (.hmacSha256Op w_tag)) rfl]; rw [List.length_append]
          dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
            Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
            ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
            sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
            Append.append, List.append, List.length]
          omega
        · have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
          dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp, sessSymTagLenSharp]
          simp only [hw1024, ↓reduceIte]
          erw [mkCapTagEntry_lQ]; dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [false] (.sym (.hmacSha256Op w_tag)) rfl]; rw [List.length_append]
          dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
            Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
            ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
            sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
            Append.append, List.append, List.length]
          omega
      · have htag := sessOpTagBits_sym_sharp o (fun w hw => hH ⟨w, hw⟩)
        cases o with
        | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
        | _ =>
          dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp, sessSymTagLenSharp]
          erw [mkCapTagEntry_lQ]; dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [false] (.sym _) rfl]; rw [List.length_append]
          dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
            Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
            ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
            sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
            Append.append, List.append, List.length]
          generalize (sessOpTagBits _).length = tl at htag ⊢
          dsimp only at htag
          omega
    · have htag := sessOpTagBits_grp_sharp o
      cases o <;>
        (dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp, sessGrpTagLenSharp]
         erw [mkCapTagEntry_lQ]; dsimp only [grpOpDomSer]
         erw [sessDomSer_len_eq' w [false] (.grp _) rfl]; rw [List.length_append]
         dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
           Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
           ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
           sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
           Append.append, List.append, List.length]
         generalize (sessOpTagBits _).length = tl at htag ⊢
         dsimp only at htag
         omega)
    · have htag := sessOpTagBits_ptDec_le8
      dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp]
      erw [mkCapTagEntry_lQ]; dsimp only [ptDecDomSer]
      erw [sessDomSer_len_eq' w [false] .ptDec rfl]; rw [List.length_append]
      dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
        ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
        sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
        Append.append, List.append, List.length]
      omega
    · have htag := sessOpTagBits_curve_le12 o
      cases o <;>
        (dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp]
         erw [mkCapTagEntry_lQ]; dsimp only [curveOpDomSer]
         erw [sessDomSer_len_eq' w [false] (.curve _) rfl]; rw [List.length_append]
         dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
           Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
           ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
           sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
           Append.append, List.append, List.length]
         omega)
    · have htag := sessOpTagBits_spqr_sharp o
      dsimp only [sessBasePtPrfQueryCodeTight]
      split_ifs with ho
      · cases o <;> first
          | exact Bool.noConfusion ho
          | (dsimp only [sessPtTagLenSharp, sessSpqrTagLenSharp]
             erw [mkCapTagEntry_lQ]; dsimp only [spqrFlatOpDomSer]
             erw [sessDomSer_len_eq' w [false] (.spqr _) rfl]; rw [List.length_append]
             dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
               Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
               ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
               sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
               Append.append, List.append, List.length]
             generalize (sessOpTagBits _).length = tl at htag ⊢
             dsimp only at htag
             omega)
      · cases o <;> first
          | exact absurd rfl ho
          | (have hcod : sLayPtPlainLen
                ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
                  (extractPtPrfBaseIface ℓ Pt)).cod (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) = 1205 :=
               spqrChainAddEpoch_cod_plainLen (ℓ := ℓ) (Pt := Pt)
             dsimp only [sessPtTagLenSharp, sessSpqrTagLenSharp]
             erw [mkCapTagEntry_lQ]
             rw [spqrChainAddEpochDomSer_len_eq, hcod]
             generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tl at htag ⊢
             dsimp only [List.length] at htag ⊢
             omega)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · have htag := sessOpTagBits_samplePt_le8
        dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp]
        erw [mkCapTagEntry_lQ]; dsimp only [samplePtDomSer]
        erw [sessDomSer_len_eq' w [false] .samplePt rfl]; rw [List.length_append]
        dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
          Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
          ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
          sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
          Append.append, List.append, List.length]
        omega
    · have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
          12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
        prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
      dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLenSharp]
      erw [mkCapTagEntry_lQ, hdom]
      dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
        ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
        sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
        Append.append, List.append, List.length]
      omega) sessPtTagLenSharp_ge_6

theorem sessCoinBaseQueryCodeTight_clamp_queryLBy_sharp {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy sessCoinTagLenSharp (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  QueryLBy.clampQueryCode coinSmallTag (fun g hs => by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    · have htag := sessOpTagBits_ptEnc_le6
      dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp]
      erw [mkCapTagEntry_lQ]; dsimp only [ptEncDomSer]
      erw [sessDomSer_len_eq' w [] .ptEnc rfl]; rw [List.length_append]
      dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
        ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
        sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
        Append.append, List.append, List.length]
      omega
    · by_cases hH : ∃ w_tag, o = .hmacSha256Op w_tag
      · rcases hH with ⟨w_tag, rfl⟩
        by_cases hw1024 : w_tag.val < 1024
        · have htag := sessOpTagBits_hmac_small w_tag hw1024
          dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp, sessSymTagLenSharp]
          simp only [hw1024, ↓reduceIte]
          erw [mkCapTagEntry_lQ]; dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [] (.sym (.hmacSha256Op w_tag)) rfl]; rw [List.length_append]
          dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
            Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
            ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
            sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
            Append.append, List.append, List.length]
          omega
        · have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
          dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp, sessSymTagLenSharp]
          simp only [hw1024, ↓reduceIte]
          erw [mkCapTagEntry_lQ]; dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [] (.sym (.hmacSha256Op w_tag)) rfl]; rw [List.length_append]
          dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
            Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
            ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
            sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
            Append.append, List.append, List.length]
          omega
      · have htag := sessOpTagBits_sym_sharp o (fun w hw => hH ⟨w, hw⟩)
        cases o with
        | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
        | _ =>
          dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp, sessSymTagLenSharp]
          erw [mkCapTagEntry_lQ]; dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [] (.sym _) rfl]; rw [List.length_append]
          dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
            Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
            ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
            sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
            Append.append, List.append, List.length]
          generalize (sessOpTagBits _).length = tl at htag ⊢
          dsimp only at htag
          omega
    · have htag := sessOpTagBits_grp_sharp o
      cases o <;>
        (dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp, sessGrpTagLenSharp]
         erw [mkCapTagEntry_lQ]; dsimp only [grpOpDomSer]
         erw [sessDomSer_len_eq' w [] (.grp _) rfl]; rw [List.length_append]
         dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
           Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
           ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
           sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
           Append.append, List.append, List.length]
         generalize (sessOpTagBits _).length = tl at htag ⊢
         dsimp only at htag
         omega)
    · have htag := sessOpTagBits_ptDec_le8
      dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp]
      erw [mkCapTagEntry_lQ]; dsimp only [ptDecDomSer]
      erw [sessDomSer_len_eq' w [] .ptDec rfl]; rw [List.length_append]
      dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
        Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
        ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
        sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
        Append.append, List.append, List.length]
      omega
    · have htag := sessOpTagBits_curve_le12 o
      cases o <;>
        (dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp]
         erw [mkCapTagEntry_lQ]; dsimp only [curveOpDomSer]
         erw [sessDomSer_len_eq' w [] (.curve _) rfl]; rw [List.length_append]
         dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
           Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
           ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
           sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
           Append.append, List.append, List.length]
         omega)
    · have htag := sessOpTagBits_spqr_sharp o
      dsimp only [sessCoinBaseQueryCodeTight]
      split_ifs with ho
      · cases o <;> first
          | exact Bool.noConfusion ho
          | (dsimp only [sessCoinTagLenSharp, sessSpqrTagLenSharp]
             erw [mkCapTagEntry_lQ]; dsimp only [spqrFlatOpDomSer]
             erw [sessDomSer_len_eq' w [] (.spqr _) rfl]; rw [List.length_append]
             dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
               Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
               ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
               sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
               Append.append, List.append, List.length]
             generalize (sessOpTagBits _).length = tl at htag ⊢
             dsimp only at htag
             omega)
      · cases o <;> first
          | exact absurd rfl ho
          | (have hcod : sLayPtPlainLen
                ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod
                  (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) = 1205 :=
               spqrChainAddEpoch_cod_plainLen (ℓ := ℓ) (Pt := Pt)
             dsimp only [sessCoinTagLenSharp, sessSpqrTagLenSharp]
             erw [mkCapTagEntry_lQ]
             rw [spqrChainAddEpochDomSer_len_eq, hcod]
             generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tl at htag ⊢
             dsimp only [List.length] at htag ⊢
             omega)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · have htag := sessOpTagBits_samplePt_le8
        dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLenSharp]
        erw [mkCapTagEntry_lQ]; dsimp only [samplePtDomSer]
        erw [sessDomSer_len_eq' w [] .samplePt rfl]; rw [List.length_append]
        dsimp only [sessCoinBaseIface, sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get,
          Option.map, sessTblC, sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none',
          ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl, spqrTbl, ReductionDsl.AtomicUnifBase.sort,
          sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
          Append.append, List.append, List.length]
        omega
    · exact nomatch g₀) sessCoinTagLenSharp_ge_6

theorem liftOpMacroL_sessPt_sharp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => sessPtTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inl g)) o ≤
      sharpOpMacroLDyn o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · exact pureOpLenTight_add12_le_sharp p
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem liftOpMacroL_sessCoin_sharp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) :
    liftOpMacroL (sessTblC ℓ Pt C K Dh encPt encT decT lam) sessOpLenTight
        (fun g => sessCoinTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inl g)) o ≤
      sharpOpMacroLDyn o := by
  rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
  · exact pureOpLenTight_add12_le_sharp p
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem liftSampMacroL_ptStblPt_sharp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (s : (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)).smp.Samp) :
    liftSampMacroL (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) 75
        (fun s' => sessPtTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inl s'))) s ≤
      sharpSampM s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

theorem liftSampMacroL_ptStblCoin_sharp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (s : (coinOnlyIface ℓ Pt).smp.Samp) :
    liftSampMacroL (ptStblC ℓ Pt) 75
        (fun s' => sessCoinTagLenSharp (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inl s'))) s ≤
      sharpSampM s := by
  rcases s with _ | _ | (_ | _ | _ | _) <;> exact le_rfl

theorem sessCoinTagLenSharp_ptEq_ge_48 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag)
    (hg : (ptEqTagCoin? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) g).isSome = true) :
    48 ≤ sessCoinTagLenSharp g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · cases o <;> first | exact Bool.noConfusion hg | (dsimp only [sessCoinTagLenSharp, sessGrpTagLenSharp]; omega)
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · exact nomatch g₀

theorem sessPtTagLenSharp_ptEq_ge_48 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag)
    (hg : (ptEqTagBase? (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) g).isSome = true) :
    48 ≤ sessPtTagLenSharp g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
  · exact nomatch h
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · cases o <;> first | exact Bool.noConfusion hg | (dsimp only [sessPtTagLenSharp, sessGrpTagLenSharp]; omega)
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg
  · exact Bool.noConfusion hg

end SharpSpkQueryLBy

theorem bits_succ_le (q : ℕ) : bits (q + 1) ≤ bits q + 1 := by
  by_cases hq0 : q = 0
  · subst hq0; decide
  · have h1 : bits (q + 1) ≤ bits (2 * q) := bits_mono (by omega)
    have h2 : bits (2 * q) = bits q + 1 := by
      unfold bits; rw [Nat.mul_comm, Nat.log_mul_base (by decide) hq0]
    omega

end Computational.Proofs.WordRAM.Session.TightAdviceSpkSharp
