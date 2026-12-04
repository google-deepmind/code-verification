/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import fsTbl / sessTbl appear in exported TblPost theorems
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode / sessSmallTag appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import fsPadIface appears in exported fsSmallAdvTag / QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import fsaeadPubQC / slotOtccaQC / saltPrfQC / wireOtccaQC / fsCoinQC appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import fsCoinPadIfaceR appears in exported fsSmallCoinTag / QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps  -- proof-setup: allow-public-import coinSmallTag / ptSmallTag appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import *_opCap QueryCodes appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import spkPureRestQueryCode appears in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight / sessCoinBaseQueryCodeTight appear in exported QueryLBy theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceCore  -- proof-setup: allow-public-import QueryLBy / TblPostLen6 / TblPostOpW0 / TblPostLitW0 appear in exported theorems
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.Templates.ListMap
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SessCapTagEntry

/-!
# Tight Per-Tag `QueryLBy` and `OpQTbl` Post-Expression Lemmas (`TightAdviceQC`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Supplies the sharp per-tag `QueryLBy` bounds (`1100` on all flat primitives and non-`cr`/`df`
challengers, `1250` on `df.df`, `1650` on `.spqrChainFromVn`, `1700` on `f8.cr`/`df.cr`,
`2850` on `.spqrChainAddEpoch`, `120` on `spkPureRestQueryCode`) and `TblPostLen6`/`TblPostOpW0`/
`TblPostLitW0` instances for `fsTbl` and `sessTbl` across all 34 Session reductions.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG FsPubG PrngG PtPrfG SaltPrfG SlotG WireG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec natToBits)
open ReductionDsl (AtomicCurveCheckOp AtomicGroupOp AtomicSpqrKemOp AtomicSymOp B BV256 FSAEADTag Iface
  OTCCATag PlainT PtT SMTag SMTagDF U32 U64 atomicFsOps atomicSessionOps atomicSig ckaTargetIface
  derivedMsgKeysT extractPtPrfBaseIface fig8HdrT fig8PubAdT fig8SmIface fig8SmIfaceDF fsRecvStT
  fsRrT fsSendStT fsaeadHeaderIface fsaeadPubTargetIface lctT lpubT prngTargetIface
  saltPrfTargetIface slotAdT slotOtccaTargetIface wireOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)

namespace Computational.Proofs.WordRAM.Session.TightAdviceQC

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum curveTbl fig8Tbl fsTbl
  grpTbl ptDecTbl ptEncTbl sessIface sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (foldrBLen)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalPrefix ckaChalSer curveOpDomSer
  extractPtPrfChalSer fig8SmChalPrefix fig8SmChalSer fig8SmDFChalPrefix fig8SmDFChalSer
  fsaeadChalPrefix fsaeadHeaderChalSer fsaeadPubChalSer grpOpDomSer otccaChalPrefix prngChalPrefix
  prngChalSer ptDecDomSer ptEncDomSer regQ_ge13 saltPrfChalSer samplePtDomSer sessDomSer
  sessDomTy sessOpTagBits sessOpTagBits_eq slotOtccaChalSer spqrFlatOpDomSer symOpDomSer)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (crPostExpr f8ChalQC_at fsChalQC_at
  mkNativeChalQueryCodeCap_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessPtIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkNativeChalQueryCode mkSessPrimTagCode
  mkSessQueryCodeOfChal reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  flatSer_len_eq navLen navStepsLen prefixedFlatSer_len_eq sLayPtCapLen sLayPtDesLenCap_eq
  sLayPtDesLen_eq sLayPtPlainLen sessSmallOp sessSmallTag)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8ChalQC_tight fsChalQC_tight
  mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsPadIface)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCovPrimCode fsaeadPubQC saltPrfQC
  slotOtccaQC wireOtccaChalSerLen wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsCoinPadIfaceR)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withBaseSmp)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessPrimTagCodePt
  mkSessQueryCodeAll)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (mkCapTagEntry_lQ sessDomSer_len_eq'
  sessOpTagBits_len_le_of_small spqrChainAddEpochDomSer_len_eq spqrChainAddEpoch_cod_plainLen)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (coinSmallTag ptSmallTag)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaSessQueryCode_opCap dfChalQC_tight
  dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8ChalQC_tight35 f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fsSessQueryCode_opCap mkSessQueryCodeAll_opCap mkSessQueryCodeOfChal_opCap
  prngSessQueryCode_opCap)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfQueryCodeTight
  sessCoinBaseQueryCodeTight)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (QueryLBy TblPostLen6 TblPostLitW0
  TblPostOpW0)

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

private theorem findIdx_go_le {α : Type} (p : α → Bool) :
    ∀ (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length
  | [], acc => by simp [List.findIdx.go]
  | _ :: l, acc => by
      simp only [List.findIdx.go, List.length_cons]
      split
      · omega
      · have := findIdx_go_le p l (acc + 1); omega

private theorem idxOf_le_length {α : Type} [BEq α] (a : α) (l : List α) :
    l.idxOf a ≤ l.length := by
  simpa [List.idxOf, List.findIdx] using findIdx_go_le (· == a) l 0

private theorem sessOpTagBits_sym_le (o : AtomicSymOp) (hne : ∀ w, o ≠ .hmacSha256Op w) :
    (sessOpTagBits (.sym o)).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  have h0 : (BitCodec.encode (0 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
  have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by
    have := idxOf_le_length o symOpList
    have hL : symOpList.length = 10 := rfl
    omega
  have hi : (BitCodec.encode (symOpList.idxOf o + 1)).length ≤ 10 :=
    encode_nat_len_le (k := 4) hidx
  cases o with
  | hmacSha256Op w => exact absurd rfl (hne w)
  | _ =>
      change (BitCodec.encode (0 : Nat) ++ BitCodec.encode (_ + 1)).length ≤ 18
      rw [List.length_append]
      omega

private theorem sessOpTagBits_grp_le (o : AtomicGroupOp) :
    (sessOpTagBits (.grp o)).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  have h1 : (BitCodec.encode (1 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
  have hidx : grpOpList.idxOf o < 2 ^ 4 := by
    have := idxOf_le_length o grpOpList
    have hL : grpOpList.length = 8 := rfl
    omega
  have hi : (BitCodec.encode (grpOpList.idxOf o)).length ≤ 10 :=
    encode_nat_len_le (k := 4) hidx
  change (BitCodec.encode (1 : Nat) ++ BitCodec.encode (grpOpList.idxOf o)).length ≤ 18
  rw [List.length_append]
  omega

private theorem sessOpTagBits_spqr_le (o : AtomicSpqrKemOp) :
    (sessOpTagBits (.spqr o)).length ≤ 16 := by
  rw [sessOpTagBits_eq]
  have h2 : (BitCodec.encode (2 : Nat)).length ≤ 6 := encode_nat_len_le (k := 2) (by decide)
  have hidx : spqrOpList.idxOf o < 2 ^ 4 := by
    have := idxOf_le_length o spqrOpList
    have hL : spqrOpList.length = 12 := rfl
    omega
  have hi : (BitCodec.encode (spqrOpList.idxOf o)).length ≤ 10 :=
    encode_nat_len_le (k := 4) hidx
  change (BitCodec.encode (2 : Nat) ++ BitCodec.encode (spqrOpList.idxOf o)).length ≤ 16
  rw [List.length_append]
  omega

private theorem sessOpTagBits_curve_le (o : AtomicCurveCheckOp) :
    (sessOpTagBits (.curve o)).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  have h5 : (BitCodec.encode (5 : Nat)).length ≤ 8 := encode_nat_len_le (k := 3) (by decide)
  have hidx : curveOpList.idxOf o < 2 ^ 4 := by
    have := idxOf_le_length o curveOpList
    have hL : curveOpList.length = 2 := rfl
    omega
  have hi : (BitCodec.encode (curveOpList.idxOf o)).length ≤ 10 :=
    encode_nat_len_le (k := 4) hidx
  change (BitCodec.encode (5 : Nat) ++ BitCodec.encode (curveOpList.idxOf o)).length ≤ 18
  rw [List.length_append]
  omega

private theorem sessOpTagBits_ptEnc_le : (sessOpTagBits .ptEnc).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  exact (encode_nat_len_le (n := 3) (k := 3) (by decide)).trans (by omega)

private theorem sessOpTagBits_ptDec_le : (sessOpTagBits .ptDec).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  exact (encode_nat_len_le (n := 4) (k := 3) (by decide)).trans (by omega)

private theorem sessOpTagBits_samplePt_le : (sessOpTagBits .samplePt).length ≤ 18 := by
  rw [sessOpTagBits_eq]
  exact (encode_nat_len_le (n := 6) (k := 3) (by decide)).trans (by omega)

/-! ## §1. `TblPostLen6`, `TblPostOpW0`, `TblPostLitW0` for `fsTbl` and `sessTbl` -/

section TblPost

theorem fsTbl_postLen6 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opL : (atomicFsOps ℓ Pt C encT).Op → ℕ) :
    TblPostLen6 (fsTbl ℓ Pt pe C encT) opL := by
  rintro (p | (⟨⟩ | o)) h
  · exact nomatch h
  · exact le_rfl
  · cases o <;> exact le_rfl

theorem fsTbl_postOpW0 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opW : (atomicFsOps ℓ Pt C encT).Op → ℕ) :
    TblPostOpW0 (fsTbl ℓ Pt pe C encT) opW := by
  rintro (p | (⟨⟩ | o)) h
  · exact nomatch h
  · rfl
  · cases o <;> rfl

theorem fsTbl_postLitW0 {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    TblPostLitW0 (fsTbl ℓ Pt pe C encT) := by
  rintro (p | (⟨⟩ | o)) h
  · exact nomatch h
  · rfl
  · cases o <;> rfl

theorem sessTbl_postLen6 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opL : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ) :
    TblPostLen6 (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) opL := by
  rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) h
  · exact nomatch h
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl
  · exact le_rfl
  · cases o <;> exact le_rfl
  · cases o <;> exact le_rfl

theorem sessTbl_postOpW0 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (opW : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ) :
    TblPostOpW0 (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) opW := by
  rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) h
  · exact nomatch h
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl

theorem sessTbl_postLitW0 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    TblPostLitW0 (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) := by
  rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o) h
  · exact nomatch h
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl

end TblPost

/-! ## §2. Tight `QueryLBy (fun _ => 1100)` for All 5 FS Query Codes (`S2`) -/

section FsQueryLBy

/-- Public tag predicate on `fsPadIface` bounding parametric `.hmacSha256Op w` tags to
`w.1 < 2 ^ 32`. -/
@[expose] def fsSmallAdvTag {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (fsPadIface ℓ Pt C encT W I).Tag → Bool
  | .inl (.inl ⟨.inr (.inr (.hmacSha256Op w_tag)), _⟩) => decide (w_tag.1 < 2 ^ 32)
  | _ => true

/-- Public tag predicate on `fsCoinPadIfaceR` bounding parametric `.hmacSha256Op w` tags to
`w.1 < 2 ^ 32`. -/
@[expose] def fsSmallCoinTag {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto}
    {encT : Pt → PublicKey} {hw0 : 0 < w} :
    (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag → Bool
  | .inl (.inl ⟨.inr (.inr (.hmacSha256Op w_tag)), _⟩) => decide (w_tag.1 < 2 ^ 32)
  | _ => true

private theorem len_fsCovPrimCode_le_1100 {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (hw0 : 0 < w) (pre : List Bool) (hpre : pre.length ≤ 1)
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true })
    (hs : match o.1 with
      | .inr (.inr (.hmacSha256Op w_tag)) => decide (w_tag.1 < 2 ^ 32) = true
      | _ => True) :
    (fsCovPrimCode ℓ Pt w hw0 n pre o).2.1 + 6 ≤ 1100 := by
  rcases o with ⟨p | (⟨⟩ | symOp), h⟩
  · exact nomatch h
  · have htag := sessOpTagBits_ptEnc_le
    unfold fsCovPrimCode sessDomSer
    dsimp only
    erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
    rw [List.length_append]
    dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
      HAppend.hAppend, Append.append, List.append, List.length]
    omega
  · by_cases hH : ∃ w_tag, symOp = .hmacSha256Op w_tag
    · rcases hH with ⟨w_tag, rfl⟩
      have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
      unfold fsCovPrimCode sessDomSer
      dsimp only
      erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
      rw [List.length_append]
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
    · have htag := sessOpTagBits_sym_le symOp (fun w hw => hH ⟨w, hw⟩)
      cases symOp with
      | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
      | _ =>
        unfold fsCovPrimCode sessDomSer
        dsimp only
        erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
        rw [List.length_append]
        dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]
        omega

theorem fsaeadPubQC_clamp_queryLBy {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (fsaeadPubQC ℓ Pt C encT w hw0 n q)) :=
  QueryLBy.clampQueryCode fsSmallAdvTag (fun g hs => by
    rcases g with (o | (s | g₀)) | _
    · refine len_fsCovPrimCode_le_1100 hw0 [false] (by decide) o ?_
      rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
      · exact nomatch ho
      · trivial
      · cases symOp with
        | hmacSha256Op _ => exact hs
        | _ => trivial
    · exact nomatch s.2
    · cases g₀ <;>
        (dsimp only [fsaeadPubQC, fsaeadPubChalSer, fsaeadChalPrefix]
         erw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
         dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
           HAppend.hAppend, Append.append, List.append, List.length]
         omega)
    · show 0 + 6 ≤ 1100; omega) (fun _ => by omega)

theorem slotOtccaQC_clamp_queryLBy {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (slotOtccaQC ℓ Pt C encT w hw0 n)) :=
  QueryLBy.clampQueryCode fsSmallAdvTag (fun g hs => by
    rcases g with (o | (s | g₀)) | _
    · refine len_fsCovPrimCode_le_1100 hw0 [false] (by decide) o ?_
      rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
      · exact nomatch ho
      · trivial
      · cases symOp with
        | hmacSha256Op _ => exact hs
        | _ => trivial
    · exact nomatch s.2
    · cases g₀ <;>
        (dsimp only [slotOtccaQC, slotOtccaChalSer, otccaChalPrefix]
         erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
         dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
           HAppend.hAppend, Append.append, List.append, List.length]
         omega)
    · show 0 + 6 ≤ 1100; omega) (fun _ => by omega)

theorem saltPrfQC_clamp_queryLBy {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (saltPrfQC ℓ Pt C encT w hw0 n)) :=
  QueryLBy.clampQueryCode fsSmallAdvTag (fun g hs => by
    rcases g with (o | (s | g₀)) | _
    · refine len_fsCovPrimCode_le_1100 hw0 [false] (by decide) o ?_
      rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
      · exact nomatch ho
      · trivial
      · cases symOp with
        | hmacSha256Op _ => exact hs
        | _ => trivial
    · exact nomatch s.2
    · cases g₀
      dsimp only [saltPrfQC, saltPrfChalSer]
      erw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
    · show 0 + 6 ≤ 1100; omega) (fun _ => by omega)

theorem wireOtccaQC_clamp_queryLBy {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallAdvTag (wireOtccaQC ℓ Pt C encT w hw0 n)) :=
  QueryLBy.clampQueryCode fsSmallAdvTag (fun g hs => by
    rcases g with (o | (s | g₀)) | _
    · refine len_fsCovPrimCode_le_1100 hw0 [false] (by decide) o ?_
      rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
      · exact nomatch ho
      · trivial
      · cases symOp with
        | hmacSha256Op _ => exact hs
        | _ => trivial
    · exact nomatch s.2
    · cases g₀ <;>
        (dsimp only [wireOtccaQC, wireOtccaChalSerLen]
         erw [flatSer_len_eq, sLayPtDesLen_eq]
         dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
           HAppend.hAppend, Append.append, List.append, List.length]
         omega)
    · show 0 + 6 ≤ 1100; omega) (fun _ => by omega)

theorem fsCoinQC_clamp_queryLBy {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w) :
    QueryLBy (fun _ => 1100)
      (clampQueryCode fsSmallCoinTag (fsCoinQC ℓ Pt C encT w hw0 n)) :=
  QueryLBy.clampQueryCode fsSmallCoinTag (fun g hs => by
    rcases g with (o | (s | g₀)) | _
    · refine len_fsCovPrimCode_le_1100 hw0 [] (by decide) o ?_
      rcases o with ⟨p | (⟨⟩ | symOp), ho⟩
      · exact nomatch ho
      · trivial
      · cases symOp with
        | hmacSha256Op _ => exact hs
        | _ => trivial
    · exact nomatch s.2
    · exact nomatch g₀
    · show 0 + 6 ≤ 1100; omega) (fun _ => by omega)

end FsQueryLBy

/-! ## §3. Tight Per-Tag `QueryLBy` for `Fig8Compile.sessBaseIface` (`Fig8`, `OuterDF`, `Sim`) -/

section SessBaseQueryLBy

/-- Sharp per-tag query-code length bound on `Fig8Compile.sessBaseIface`:
`1100` on all flat primitives (except `.spqrChainFromVn = 1650`), `2850` on `.spqrChainAddEpoch`,
and `chalLen g₀` on target challenger tags. -/
@[expose] def sessBaseTagLen {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (chalLen : I.Tag → ℕ) :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → ℕ
  | .inl ⟨.inr .spqrChainFromVn, _⟩ => 1650
  | .inl ⟨.inr .spqrChainAddEpoch, _⟩ => 2850
  | .inr (.inr g₀) => chalLen g₀
  | _ => 1100

/-- Per-tag challenger length bound for `Fig8G` (`1700` on `.cr`, `1100` on all others). -/
@[expose] def f8ChalTagLen : SMTag → ℕ
  | .cr => 1700
  | _ => 1100

/-- Per-tag challenger length bound for `Fig8DFG` (`1700` on `.cr`, `1250` on `.df`, `1100` on
all others). -/
@[expose] def dfChalTagLen : SMTagDF → ℕ
  | .cr => 1700
  | .df => 1250
  | _ => 1100

private theorem sessBaseTagLen_ge_6 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {chalLen : I.Tag → ℕ} (h6 : ∀ g₀, 6 ≤ chalLen g₀)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    6 ≤ sessBaseTagLen chalLen g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · dsimp only [sessBaseTagLen]; omega
  · dsimp only [sessBaseTagLen]; omega
  · dsimp only [sessBaseTagLen]; omega
  · dsimp only [sessBaseTagLen]; omega
  · dsimp only [sessBaseTagLen]; omega
  · cases o <;> (dsimp only [sessBaseTagLen]; omega)
  · dsimp only [sessBaseTagLen]; omega
  · exact h6 g₀

private theorem mkSessPrimTagCode_lQ_eq {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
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

private theorem mkSessPrimTagCodePt_lQ_eq {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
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

private theorem flatPrim_lQ_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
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
    (mkSessQueryCodeOfChal hI w hw0 cap chalQC).lQ g + 6 ≤ sessBaseTagLen chalLen g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · have htag := sessOpTagBits_ptEnc_le
    dsimp only [mkSessQueryCodeOfChal, sessBaseTagLen]
    erw [mkSessPrimTagCode_lQ_eq]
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
      have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
      dsimp only [mkSessQueryCodeOfChal, sessBaseTagLen]
      erw [mkSessPrimTagCode_lQ_eq]
      dsimp only [symOpDomSer]
      erw [sessDomSer_len_eq' w [false] (.sym (.hmacSha256Op w_tag)) rfl]
      rw [List.length_append]
      dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
        navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
      generalize (sessOpTagBits _).length = tl at htag ⊢
      omega
    · have htag := sessOpTagBits_sym_le o (fun w hw => hH ⟨w, hw⟩)
      cases o with
      | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
      | _ =>
        dsimp only [mkSessQueryCodeOfChal, sessBaseTagLen]
        erw [mkSessPrimTagCode_lQ_eq]
        dsimp only [symOpDomSer]
        erw [sessDomSer_len_eq' w [false] (.sym _) rfl]
        rw [List.length_append]
        dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
          Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
          fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
          spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen,
          flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
        generalize (sessOpTagBits _).length = tl at htag ⊢
        omega
  · have htag := sessOpTagBits_grp_le o
    cases o <;>
      (dsimp only [mkSessQueryCodeOfChal, sessBaseTagLen]
       erw [mkSessPrimTagCode_lQ_eq]
       dsimp only [grpOpDomSer]
       erw [sessDomSer_len_eq' w [false] (.grp _) rfl]
       rw [List.length_append]
       dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen,
         flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
       omega)
  · have htag := sessOpTagBits_ptDec_le
    dsimp only [mkSessQueryCodeOfChal, sessBaseTagLen]
    erw [mkSessPrimTagCode_lQ_eq]
    dsimp only [ptDecDomSer]
    erw [sessDomSer_len_eq' w [false] .ptDec rfl]
    rw [List.length_append]
    dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
      navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
    omega
  · have htag := sessOpTagBits_curve_le o
    cases o <;>
      (dsimp only [mkSessQueryCodeOfChal, sessBaseTagLen]
       erw [mkSessPrimTagCode_lQ_eq]
       dsimp only [curveOpDomSer]
       erw [sessDomSer_len_eq' w [false] (.curve _) rfl]
       rw [List.length_append]
       dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen,
         flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
       omega)
  · have htag := sessOpTagBits_spqr_le o
    dsimp only [mkSessQueryCodeOfChal]
    split_ifs with ho
    · cases o <;> first
        | exact Bool.noConfusion ho
        | (dsimp only [sessBaseTagLen]
           erw [mkSessPrimTagCode_lQ_eq]
           dsimp only [spqrFlatOpDomSer]
           erw [sessDomSer_len_eq' w [false] (.spqr _) rfl]
           rw [List.length_append]
           dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen,
             flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append, List.append,
             List.length]
           generalize (sessOpTagBits _).length = tl at htag ⊢
           omega)
    · cases o <;> first
        | exact absurd rfl ho
        | (dsimp only [sessBaseTagLen]; omega)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · have htag := sessOpTagBits_samplePt_le
      dsimp only [mkSessQueryCodeOfChal, sessBaseTagLen]
      erw [mkSessPrimTagCode_lQ_eq]
      dsimp only [samplePtDomSer]
      erw [sessDomSer_len_eq' w [false] .samplePt rfl]
      rw [List.length_append]
      dsimp only [sessBaseIface, sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen,
        navLen, navStepsLen, HAppend.hAppend, Append.append, List.append, List.length]
      generalize (sessOpTagBits _).length = tl at htag ⊢
      omega
  · exact hChal g₀

theorem mkSessQueryCodeOfChal_opCap_clamp_queryLBy {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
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
      (sessBaseTagLen chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (clampQueryCode sessSmallTag (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC))) :=
  QueryLBy.reSampQC _ (QueryLBy.clampQueryCode sessSmallTag (fun g hs => by
    dsimp only [mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap]
    exact flatPrim_lQ_le hw0 hI _ chalQC hChal g hs) (sessBaseTagLen_ge_6 h6))

theorem mkSessQueryCodeAll_opCap_clamp_queryLBy {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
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
      (sessBaseTagLen chalLen)
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (clampQueryCode sessSmallTag (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC))) :=
  QueryLBy.reSampQC _ (QueryLBy.clampQueryCode sessSmallTag (fun g hs => by
    by_cases hAdd : ∃ hh, g = .inl ⟨.inr .spqrChainAddEpoch, hh⟩
    · rcases hAdd with ⟨hh, rfl⟩
      have htag := sessOpTagBits_spqr_le .spqrChainAddEpoch
      have hcod : sLayPtPlainLen ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod
          (.inl ⟨.inr .spqrChainAddEpoch, hh⟩)) = 1205 :=
        spqrChainAddEpoch_cod_plainLen (ℓ := ℓ) (Pt := Pt)
      dsimp only [mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll,
        sessBaseTagLen]
      split_ifs with ho
      · exact absurd ho (by decide)
      · erw [mkSessPrimTagCodePt_lQ_eq]
        rw [spqrChainAddEpochDomSer_len_eq, hcod]
        generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tl at htag ⊢
        dsimp only [List.length]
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
      exact flatPrim_lQ_le hw0 hI _ chalQC hChal g hs) (sessBaseTagLen_ge_6 h6))

theorem ckaSessQueryCode_opCap_clamp_queryLBy {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))
      (sessBaseTagLen (fun _ => 1100))
      (reSampQC
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capChal))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy hw0 _ capOp _ (fun _ => by omega) fun g₀ => by
    cases g₀ <;>
      (dsimp only [mkNativeChalQueryCode, ckaChalSer, ckaChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
       dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

theorem prngSessQueryCode_opCap_clamp_queryLBy {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (capOp : SessOp → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))
      (sessBaseTagLen (fun _ => 1100))
      (reSampQC
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capChal))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy hw0 _ capOp _ (fun _ => by omega) fun g₀ => by
    cases g₀ <;>
      (dsimp only [mkNativeChalQueryCode, prngChalSer, prngChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLen_eq]
       dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

theorem fsSessQueryCode_opCap_clamp_queryLBy {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      (sessBaseTagLen (fun _ => 1100))
      (reSampQC
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy hw0 _ capOp _ (fun _ => by omega) fun g₀ => by
    cases g₀ <;>
      (dsimp only [fsChalQC_tight, fsChalQC_at, mkNativeChalQueryCodeCap_at, fsaeadHeaderChalSer,
         fsaeadChalPrefix]
       rw [prefixedFlatSer_len_eq, sLayPtDesLenCap_eq]
       dsimp only [sLayPtCapLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
         HAppend.hAppend, Append.append, List.append, List.length]
       omega)

private theorem f8ChalQC_tight35_lQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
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

private theorem dfChalQC_tight_lQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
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

theorem f8SessQueryCode_opCap_clamp_queryLBy {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (sessBaseTagLen f8ChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (f8SessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (f8ChalQC_tight35_lQ_le hw0 capTag)

theorem dfSessQueryCode_opCap_clamp_queryLBy {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      (sessBaseTagLen dfChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeOfChal_opCap_clamp_queryLBy hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (dfChalQC_tight_lQ_le hw0 capTag)

theorem f8SessQueryCodeAll_opCap_clamp_queryLBy {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTag → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (sessBaseTagLen f8ChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeAll_opCap_clamp_queryLBy hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (f8ChalQC_tight35_lQ_le hw0 capTag)

theorem dfSessQueryCodeAll_opCap_clamp_queryLBy {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy (I := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      (sessBaseTagLen dfChalTagLen)
      (reSampQC
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
        (clampQueryCode sessSmallTag
          (dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w hw0 capOp capTag capNat))) :=
  mkSessQueryCodeAll_opCap_clamp_queryLBy hw0 _ capOp _ (fun g₀ => by cases g₀ <;> decide)
    (dfChalQC_tight_lQ_le hw0 capTag)

end SessBaseQueryLBy

/-! ## §4. Tight Per-Tag `QueryLBy` for `S1` (`spkPureRest`, `PtPrf`, `Coin`) -/

section S1QueryLBy

/-- Sharp `QueryLBy (fun _ => 120)` for `spkPureRestQueryCode`. -/
theorem spkPureRestQueryCode_queryLBy {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w) :
    QueryLBy (fun _ => 120)
      (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap) where
  len_le g := by
    by_cases hg : g = .inl (.inr (.inr ()))
    · subst hg
      have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
          12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
        prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
      dsimp only [spkPureRestQueryCode]
      erw [sLayPtDesLen_eq, hdom]
      dsimp only [sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen, List.length]
      omega
    · have hl0 : (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap).lQ g = 0 := by
        dsimp only [spkPureRestQueryCode]
        split
        · exact absurd rfl hg
        · rfl
      rw [hl0]; omega

/-- Sharp per-tag query-code length bound for `LiftCompileSessPt.sessBaseIface` (`PtPrf`). -/
@[expose] def sessPtTagLen {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface ℓ Pt (PtPrfG Pt)
      C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).Tag → ℕ
  | .inl ⟨.inr .spqrChainFromVn, _⟩ => 1650
  | .inl ⟨.inr .spqrChainAddEpoch, _⟩ => 2850
  | _ => 1100

/-- Sharp per-tag query-code length bound for `LiftCompileSessPt.sessCoinBaseIface`. -/
@[expose] def sessCoinTagLen {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface ℓ Pt
      C K Dh encPt encT decT lam).Tag → ℕ
  | .inl ⟨.inr .spqrChainFromVn, _⟩ => 1650
  | .inl ⟨.inr .spqrChainAddEpoch, _⟩ => 2850
  | _ => 1100

private theorem sessPtTagLen_ge_6 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface ℓ Pt (PtPrfG Pt)
      C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).Tag) :
    6 ≤ sessPtTagLen g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
  · exact nomatch h
  · dsimp only [sessPtTagLen]; omega
  · dsimp only [sessPtTagLen]; omega
  · dsimp only [sessPtTagLen]; omega
  · dsimp only [sessPtTagLen]; omega
  · dsimp only [sessPtTagLen]; omega
  · cases o <;> (dsimp only [sessPtTagLen]; omega)
  · dsimp only [sessPtTagLen]; omega
  · dsimp only [sessPtTagLen]; omega

private theorem sessCoinTagLen_ge_6 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface ℓ Pt
      C K Dh encPt encT decT lam).Tag) :
    6 ≤ sessCoinTagLen g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · dsimp only [sessCoinTagLen]; omega
  · dsimp only [sessCoinTagLen]; omega
  · dsimp only [sessCoinTagLen]; omega
  · dsimp only [sessCoinTagLen]; omega
  · dsimp only [sessCoinTagLen]; omega
  · cases o <;> (dsimp only [sessCoinTagLen]; omega)
  · dsimp only [sessCoinTagLen]; omega
  · exact nomatch g₀

theorem sessBasePtPrfQueryCodeTight_clamp_queryLBy {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy sessPtTagLen (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  QueryLBy.clampQueryCode ptSmallTag (fun g hs => by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
    · exact nomatch h
    · have htag := sessOpTagBits_ptEnc_le
      dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
      erw [mkCapTagEntry_lQ]
      dsimp only [ptEncDomSer]
      erw [sessDomSer_len_eq' w [false] .ptEnc rfl]
      rw [List.length_append]
      dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
    · by_cases hH : ∃ w_tag, o = .hmacSha256Op w_tag
      · rcases hH with ⟨w_tag, rfl⟩
        have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
        dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
        erw [mkCapTagEntry_lQ]
        dsimp only [symOpDomSer]
        erw [sessDomSer_len_eq' w [false] (.sym (.hmacSha256Op w_tag)) rfl]
        rw [List.length_append]
        dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
          Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]
        omega
      · have htag := sessOpTagBits_sym_le o (fun w hw => hH ⟨w, hw⟩)
        cases o with
        | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
        | _ =>
          dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
          erw [mkCapTagEntry_lQ]
          dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [false] (.sym _) rfl]
          rw [List.length_append]
          dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
            Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
            HAppend.hAppend, Append.append, List.append, List.length]
          generalize (sessOpTagBits _).length = tl at htag ⊢
          omega
    · have htag := sessOpTagBits_grp_le o
      cases o <;>
        (dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
         erw [mkCapTagEntry_lQ]
         dsimp only [grpOpDomSer]
         erw [sessDomSer_len_eq' w [false] (.grp _) rfl]
         rw [List.length_append]
         dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
           Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
           HAppend.hAppend, Append.append, List.append, List.length]
         omega)
    · have htag := sessOpTagBits_ptDec_le
      dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
      erw [mkCapTagEntry_lQ]
      dsimp only [ptDecDomSer]
      erw [sessDomSer_len_eq' w [false] .ptDec rfl]
      rw [List.length_append]
      dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
    · have htag := sessOpTagBits_curve_le o
      cases o <;>
        (dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
         erw [mkCapTagEntry_lQ]
         dsimp only [curveOpDomSer]
         erw [sessDomSer_len_eq' w [false] (.curve _) rfl]
         rw [List.length_append]
         dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
           Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
           HAppend.hAppend, Append.append, List.append, List.length]
         omega)
    · have htag := sessOpTagBits_spqr_le o
      dsimp only [sessBasePtPrfQueryCodeTight]
      split_ifs with ho
      · cases o <;> first
          | exact Bool.noConfusion ho
          | (dsimp only [sessPtTagLen]
             erw [mkCapTagEntry_lQ]
             dsimp only [spqrFlatOpDomSer]
             erw [sessDomSer_len_eq' w [false] (.spqr _) rfl]
             rw [List.length_append]
             dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
               Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
               HAppend.hAppend, Append.append, List.append, List.length]
             generalize (sessOpTagBits _).length = tl at htag ⊢
             omega)
      · cases o <;> first
          | exact absurd rfl ho
          | (have hcod : sLayPtPlainLen
                ((Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface ℓ Pt
                  (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).cod
                  (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) = 1205 :=
               spqrChainAddEpoch_cod_plainLen (ℓ := ℓ) (Pt := Pt)
             dsimp only [sessPtTagLen]
             erw [mkCapTagEntry_lQ]
             rw [spqrChainAddEpochDomSer_len_eq, hcod]
             generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tl at htag ⊢
             dsimp only [List.length]
             omega)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · have htag := sessOpTagBits_samplePt_le
        dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
        erw [mkCapTagEntry_lQ]
        dsimp only [samplePtDomSer]
        erw [sessDomSer_len_eq' w [false] .samplePt rfl]
        rw [List.length_append]
        dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
          Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]
        omega
    · have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
          12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
        prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
      dsimp only [sessBasePtPrfQueryCodeTight, sessPtTagLen]
      erw [mkCapTagEntry_lQ, hdom]
      dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessBaseIface,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega) sessPtTagLen_ge_6

theorem sessCoinBaseQueryCodeTight_clamp_queryLBy {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryLBy sessCoinTagLen (clampQueryCode coinSmallTag
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  QueryLBy.clampQueryCode coinSmallTag (fun g hs => by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    · have htag := sessOpTagBits_ptEnc_le
      dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLen]
      erw [mkCapTagEntry_lQ]
      dsimp only [ptEncDomSer]
      erw [sessDomSer_len_eq' w [] .ptEnc rfl]
      rw [List.length_append]
      dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
    · by_cases hH : ∃ w_tag, o = .hmacSha256Op w_tag
      · rcases hH with ⟨w_tag, rfl⟩
        have htag := sessOpTagBits_len_le_of_small (.sym (.hmacSha256Op w_tag)) hs
        dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLen]
        erw [mkCapTagEntry_lQ]
        dsimp only [symOpDomSer]
        erw [sessDomSer_len_eq' w [] (.sym (.hmacSha256Op w_tag)) rfl]
        rw [List.length_append]
        dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
          Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]
        omega
      · have htag := sessOpTagBits_sym_le o (fun w hw => hH ⟨w, hw⟩)
        cases o with
        | hmacSha256Op w_tag => exact absurd ⟨w_tag, rfl⟩ hH
        | _ =>
          dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLen]
          erw [mkCapTagEntry_lQ]
          dsimp only [symOpDomSer]
          erw [sessDomSer_len_eq' w [] (.sym _) rfl]
          rw [List.length_append]
          dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
            Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
            HAppend.hAppend, Append.append, List.append, List.length]
          generalize (sessOpTagBits _).length = tl at htag ⊢
          omega
    · have htag := sessOpTagBits_grp_le o
      cases o <;>
        (dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLen]
         erw [mkCapTagEntry_lQ]
         dsimp only [grpOpDomSer]
         erw [sessDomSer_len_eq' w [] (.grp _) rfl]
         rw [List.length_append]
         dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
           Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
           HAppend.hAppend, Append.append, List.append, List.length]
         omega)
    · have htag := sessOpTagBits_ptDec_le
      dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLen]
      erw [mkCapTagEntry_lQ]
      dsimp only [ptDecDomSer]
      erw [sessDomSer_len_eq' w [] .ptDec rfl]
      rw [List.length_append]
      dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
        HAppend.hAppend, Append.append, List.append, List.length]
      omega
    · have htag := sessOpTagBits_curve_le o
      cases o <;>
        (dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLen]
         erw [mkCapTagEntry_lQ]
         dsimp only [curveOpDomSer]
         erw [sessDomSer_len_eq' w [] (.curve _) rfl]
         rw [List.length_append]
         dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
           Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
           HAppend.hAppend, Append.append, List.append, List.length]
         omega)
    · have htag := sessOpTagBits_spqr_le o
      dsimp only [sessCoinBaseQueryCodeTight]
      split_ifs with ho
      · cases o <;> first
          | exact Bool.noConfusion ho
          | (dsimp only [sessCoinTagLen]
             erw [mkCapTagEntry_lQ]
             dsimp only [spqrFlatOpDomSer]
             erw [sessDomSer_len_eq' w [] (.spqr _) rfl]
             rw [List.length_append]
             dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
               Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
               HAppend.hAppend, Append.append, List.append, List.length]
             generalize (sessOpTagBits _).length = tl at htag ⊢
             omega)
      · cases o <;> first
          | exact absurd rfl ho
          | (have hcod : sLayPtPlainLen
                ((Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface ℓ Pt
                  C K Dh encPt encT decT lam).cod
                  (.inl ⟨.inr .spqrChainAddEpoch, h⟩)) = 1205 :=
               spqrChainAddEpoch_cod_plainLen (ℓ := ℓ) (Pt := Pt)
             dsimp only [sessCoinTagLen]
             erw [mkCapTagEntry_lQ]
             rw [spqrChainAddEpochDomSer_len_eq, hcod]
             generalize (sessOpTagBits (.spqr .spqrChainAddEpoch)).length = tl at htag ⊢
             dsimp only [List.length]
             omega)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · have htag := sessOpTagBits_samplePt_le
        dsimp only [sessCoinBaseQueryCodeTight, sessCoinTagLen]
        erw [mkCapTagEntry_lQ]
        dsimp only [samplePtDomSer]
        erw [sessDomSer_len_eq' w [] .samplePt rfl]
        rw [List.length_append]
        dsimp only [Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinBaseIface,
          Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessCoinPtIface, withBaseSmp, withOpQ, Sum.elim, Option.get, Option.map,
        Computational.Proofs.WordRAM.Session.LiftCompileSessPt.sessTblC, sessTblL, sessTbl,
        fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, grpTbl, ptDecTbl, curveTbl,
        spqrTbl, ReductionDsl.AtomicUnifBase.sort, sLayPtPlainLen, aSortDesLen, flatSerLen, navLen, navStepsLen,
          HAppend.hAppend, Append.append, List.append, List.length]
        omega
    · exact nomatch g₀) sessCoinTagLen_ge_6

end S1QueryLBy

end Computational.Proofs.WordRAM.Session.TightAdviceQC
