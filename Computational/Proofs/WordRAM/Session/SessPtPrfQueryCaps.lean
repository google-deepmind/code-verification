/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import clampQueryCode
public import Computational.Proofs.WordRAM.Session.SessCoinQueryCaps  -- proof-setup: allow-public-import ptSmallTag
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight
import Computational.Proofs.WordRAM.Session.KSerSmall
import Computational.Proofs.WordRAM.Session.SessCapTagEntry

/-!
# Tight `sessBasePtPrfQueryCodeTight` `QueryW` / `QueryL` / `QueryR` caps (#22)

**Not trusted.** Proof-side only.

Unrelativized and `reSampQC`-wrapped `QueryW N`, `QueryL C_L` (`4225 ≤ C_L`), and `QueryR 32`
(`3 ≤ C_R`) bounds for
`clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)`
over `LiftCompileSessPt.sessBaseIface` (paired with `SessCoinQueryCaps.ptSmallTag`), together with
unclamped `QueryW N` and `QueryR` companions and concrete Regime A (`w = 64`) / Regime B
(`w = 192`) instantiations.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Iface PtT Sig extractPtPrfBaseIface)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer extractPtPrfChalSer
  grpOpDomSer ptDecDomSer ptEncDomSer regQ_ge13 samplePtDomSer sessDomSer spqrFlatOpDomSer
  spqrOpFlat symOpDomSer)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen clampQueryCode flatSerLen
  navLen navStepsLen prefixedFlatSer_len_eq sLayPtDesLen_eq sLayPtPlainLen sessSmallOp
  sp_prefixedFlatSer)
open Computational.Proofs.WordRAM.Session.KSerSmall (sp_spqrChainAddEpochDomSer)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (sessBaseIface)
open Computational.Proofs.WordRAM.Session.SessCapTagEntry (primW_mkCapTagEntry
  sessDomSer_len_eq' sessOpTagBits_len_le_of_small spqrChainAddEpochDomSer_len_eq)
open Computational.Proofs.WordRAM.Session.SessCoinQueryCaps (ptSmallTag)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfQueryCodeTight
  spkOpCapTight_le_outer)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry)

namespace Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps

/-- Unrelativized `QueryW N` preservation under `clampQueryCode`. -/
theorem clampQueryCode_queryW_unrel {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {N : ℕ} (U : I.Tag → Bool) {qc : QueryCode I} (h : QueryW N qc) :
    QueryW N (clampQueryCode U qc) where
  primW g := by
    dsimp only [clampQueryCode]
    split_ifs
    · exact h.primW g
    · exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩

/-- `SmallP N` for the `extractPtPrfChalSer` challenger domain serializer. -/
theorem sp_extractPtPrfChalSer {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] (pre : List Bool) (o : ℕ)
    (ho : o + (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).len ≤ N) :
    SmallP N ((extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).code o) := by
  dsimp only [extractPtPrfChalSer] at ho ⊢
  exact sp_prefixedFlatSer regQ_ge13 pre (PtT (ℓ := ℓ) (Pt := Pt)) rfl o ho

/-- **Unclamped, unrelativized `QueryW N`** for `sessBasePtPrfQueryCodeTight`. -/
theorem sessBasePtPrfQueryCodeTight_queryW {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : 18 * ℓ + 2 ^ 23 ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  primW g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
    · exact nomatch h
    · dsimp only [sessBasePtPrfQueryCodeTight]
      exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN
        ((spkOpCapTight_le_outer ℓ .ptEnc).trans hcap) _
        (fun o' ho' => by
          dsimp only [ptEncDomSer, sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
    · cases o <;>
        (dsimp only [sessBasePtPrfQueryCodeTight]
         exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN
           ((spkOpCapTight_le_outer ℓ (.sym _)).trans hcap) _
           (fun o' ho' => by
             dsimp only [symOpDomSer, sessDomSer] at ho' ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _)
    · cases o <;>
        (dsimp only [sessBasePtPrfQueryCodeTight]
         exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN
           ((spkOpCapTight_le_outer ℓ (.grp _)).trans hcap) _
           (fun o' ho' => by
             dsimp only [grpOpDomSer, sessDomSer] at ho' ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _)
    · dsimp only [sessBasePtPrfQueryCodeTight]
      exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN
        ((spkOpCapTight_le_outer ℓ .ptDec).trans hcap) _
        (fun o' ho' => by
          dsimp only [ptDecDomSer, sessDomSer] at ho' ⊢
          exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
    · cases o <;>
        (dsimp only [sessBasePtPrfQueryCodeTight]
         exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN
           ((spkOpCapTight_le_outer ℓ (.curve _)).trans hcap) _
           (fun o' ho' => by
             dsimp only [curveOpDomSer, sessDomSer] at ho' ⊢
             exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _)
    · dsimp only [sessBasePtPrfQueryCodeTight]
      split_ifs with ho
      · exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN
          ((spkOpCapTight_le_outer ℓ (.spqr o)).trans hcap) _
          (fun o' ho' => by
            dsimp only [spqrFlatOpDomSer, sessDomSer] at ho' ⊢
            exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
      · cases o <;> first
          | exact absurd rfl ho
          | exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN
              ((spkOpCapTight_le_outer ℓ (.spqr .spqrChainAddEpoch)).trans hcap) _
              (fun o' ho' =>
                sp_spqrChainAddEpochDomSer hwN (by omega) regQ_ge13 [false] o' ho') _
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · dsimp only [sessBasePtPrfQueryCodeTight]
        exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN (by omega) _
          (fun o' ho' => by
            dsimp only [samplePtDomSer, sessDomSer] at ho' ⊢
            exact sp_prefixedFlatSer regQ_ge13 _ _ _ o' ho') _
    · dsimp only [sessBasePtPrfQueryCodeTight]
      exact primW_mkCapTagEntry _ hw0 hwN h512 hPtN hℓN (by omega) _
        (fun o' ho' => sp_extractPtPrfChalSer [true] o' ho') _

/-- **Unrelativized `QueryW N`** for `clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight …)`. -/
theorem sessBasePtPrfQueryCodeTight_clamp_queryW {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : 18 * ℓ + 2 ^ 23 ≤ N)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryW N (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  clampQueryCode_queryW_unrel ptSmallTag
    (sessBasePtPrfQueryCodeTight_queryW hw0 hwN h512 hPtN hℓN hcap)

private theorem sessBasePtPrf_cod_plainLen_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g : (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).Tag) :
    sLayPtPlainLen ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)).cod g) ≤ 1300 := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
  · exact nomatch h
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · cases o <;> exact Nat.le_of_ble_eq_true rfl
  · rw [show ((sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt)).cod (.inl ⟨.inr o, h⟩)) =
        ReductionDsl.AtomicSpqrKemOp.cod ℓ Pt o by cases o <;> rfl]
    cases o <;>
      (dsimp only [ReductionDsl.AtomicSpqrKemOp.cod, ReductionDsl.spqrChainT,
         ReductionDsl.spqrEpochLinkT, ReductionDsl.spqrDirT, ReductionDsl.spqrPrevEntryT,
         ReductionDsl.spqrParamsT, ReductionDsl.B, ReductionDsl.U32, ReductionDsl.U64,
         ReductionDsl.BV256, sLayPtPlainLen, aSortDesLen]
       omega)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl

/-- **Unrelativized `QueryL C_L`** (`4225 ≤ C_L`) for
`clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight …)`. -/
theorem sessBasePtPrfQueryCodeTight_clamp_queryL {ℓ w C_L : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL C_L (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) where
  len_le g := by
    dsimp only [clampQueryCode]
    split_ifs with hs
    · refine le_trans (b := 4225) ?_ hC
      rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | ⟨⟩)
      · exact nomatch h
      · have hcod := sessBasePtPrf_cod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
        have htag := sessOpTagBits_len_le_of_small .ptEnc rfl
        dsimp only [sessBasePtPrfQueryCodeTight, mkCapTagEntry]
        erw [sLayPtDesLen_eq]
        dsimp only [ptEncDomSer]
        erw [sessDomSer_len_eq' w [false] .ptEnc rfl]
        dsimp only [sessBaseIface, flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
          List.append, List.length] at hcod ⊢
        omega
      · have hcod := sessBasePtPrf_cod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
        have htag := sessOpTagBits_len_le_of_small (.sym o) (by
          cases o <;> simp [sessSmallOp, ptSmallTag] at hs ⊢; exact hs)
        cases o <;>
          (dsimp only [sessBasePtPrfQueryCodeTight, mkCapTagEntry]
           erw [sLayPtDesLen_eq]
           dsimp only [symOpDomSer]
           erw [sessDomSer_len_eq' w [false] (.sym _) rfl]
           dsimp only [sessBaseIface, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
             Append.append, List.append, List.length] at htag hcod ⊢
           omega)
      · have hcod := sessBasePtPrf_cod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.inl ⟨.inl (.inl (.inr o)), h⟩)
        have htag := sessOpTagBits_len_le_of_small (.grp o) rfl
        cases o <;>
          (dsimp only [sessBasePtPrfQueryCodeTight, mkCapTagEntry]
           erw [sLayPtDesLen_eq]
           dsimp only [grpOpDomSer]
           erw [sessDomSer_len_eq' w [false] (.grp _) rfl]
           dsimp only [sessBaseIface, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
             Append.append, List.append, List.length] at htag hcod ⊢
           omega)
      · have hcod := sessBasePtPrf_cod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam)
          (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩)
        have htag := sessOpTagBits_len_le_of_small .ptDec rfl
        dsimp only [sessBasePtPrfQueryCodeTight, mkCapTagEntry]
        erw [sLayPtDesLen_eq]
        dsimp only [ptDecDomSer]
        erw [sessDomSer_len_eq' w [false] .ptDec rfl]
        dsimp only [sessBaseIface, flatSerLen, navLen, navStepsLen, HAppend.hAppend, Append.append,
          List.append, List.length] at hcod ⊢
        omega
      · have hcod := sessBasePtPrf_cod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.inl ⟨.inl (.inr (.inr o)), h⟩)
        have htag := sessOpTagBits_len_le_of_small (.curve o) rfl
        cases o <;>
          (dsimp only [sessBasePtPrfQueryCodeTight, mkCapTagEntry]
           erw [sLayPtDesLen_eq]
           dsimp only [curveOpDomSer]
           erw [sessDomSer_len_eq' w [false] (.curve _) rfl]
           dsimp only [sessBaseIface, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
             Append.append, List.append, List.length] at htag hcod ⊢
           omega)
      · have hcod := sessBasePtPrf_cod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (.inl ⟨.inr o, h⟩)
        have htag := sessOpTagBits_len_le_of_small (.spqr o) rfl
        dsimp only [sessBasePtPrfQueryCodeTight]
        split_ifs with ho
        · cases o <;> first
            | exact Bool.noConfusion ho
            | (dsimp only [mkCapTagEntry, spqrFlatOpDomSer]
               erw [sLayPtDesLen_eq]
               erw [sessDomSer_len_eq' w [false] (.spqr _) rfl]
               dsimp only [sessBaseIface, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
                 Append.append, List.append, List.length] at htag hcod ⊢
               omega)
        · cases o <;> first
            | exact absurd rfl ho
            | (dsimp only [mkCapTagEntry]
               erw [sLayPtDesLen_eq, spqrChainAddEpochDomSer_len_eq]
               dsimp only [sessBaseIface, List.length_cons, List.length_nil] at htag hcod ⊢
               omega)
      · rcases s with _ | _ | (_ | _ | _ | _)
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h
        · have hcod := sessBasePtPrf_cod_plainLen_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (.inr (.inl ⟨.base .pt, h⟩))
          have htag := sessOpTagBits_len_le_of_small .samplePt rfl
          dsimp only [sessBasePtPrfQueryCodeTight, mkCapTagEntry]
          erw [sLayPtDesLen_eq]
          dsimp only [samplePtDomSer]
          erw [sessDomSer_len_eq' w [false] .samplePt rfl]
          dsimp only [sessBaseIface, flatSerLen, navLen, navStepsLen, HAppend.hAppend,
            Append.append, List.append, List.length] at hcod ⊢
          omega
      · have hcod := sessBasePtPrf_cod_plainLen_le (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
          (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (.inr (.inr ()))
        have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
            12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
          prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
        dsimp only [sessBasePtPrfQueryCodeTight, mkCapTagEntry]
        erw [sLayPtDesLen_eq, hdom]
        dsimp only [sessBaseIface, PtT, flatSerLen, navLen, navStepsLen, List.length_cons,
          List.length_nil] at hcod ⊢
        omega
    · omega

/-- Specialized `QueryL 4225` for `clampQueryCode ptSmallTag (sessBasePtPrfQueryCodeTight …)`. -/
theorem sessBasePtPrfQueryCodeTight_clamp_queryL_4225 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryL 4225 (clampQueryCode ptSmallTag
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) :=
  sessBasePtPrfQueryCodeTight_clamp_queryL hw0 le_rfl

end Computational.Proofs.WordRAM.Session.SessPtPrfQueryCaps
