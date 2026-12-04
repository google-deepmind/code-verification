/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFHandlerDeliver  -- proof-setup: allow-public-import srcOK_simDeliverCDF, deliverPre, deliverPost and ptEqTag appear in exported theorems
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8PrimCap appears in exported theorems
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Closed-form discharge of `#53` handler 3 (`simDeliverCDF`) `eqCt` obligations (C8B)

**Not trusted.** Discharges the three parametric `eqCt` / `mInTransitE` hypotheses of
`ChallSimDFHandlerDeliver.srcOK_simDeliverCDF` (`hBpt`, `hLct`, `hLctFit`) directly from the
tight wire codecs (`dfSessQueryCode_tight`, `fig8DFChalAnsA`, `dfTightQPre`):

1. **`ptEq` query weight (`hBpt`):** `primTagXQCap_XQ_le` with `sLayPtK .bool = 25` gives the
   sharp **`27 * capPrim`** slope (111× tighter than the generic `3002 * capPrim` in
   `mkSessQueryCodeOfChal_cap_prim_XQ_le`):
   `W.q ptEqTag (p₁, p₂) ≤ 194 * ptBitsOf Pt + 27 * capPrim + w + 3273`.
2. **Stored ciphertext byte length (`hLct`):** `encode_listBitVec8_length` (`9 * len + 1`) gives
   `9 * (toDenSM ℓ Pt .ct c).2.2.1.1.length + 1 ≤ (BitCodec.encode c).length`, both from raw
   `BitCodec.encode c` (hence directly from `fig8DFChalAnsA` on `.tr` and `.ch`) and from the
   `.dl` wire query cap `dfTightQPre Lq .dl`. Together with `exprWork_lctEqBody_sessDynKit_le`
   this discharges `hLct` at `Blct := 1377 * ((capCt / 9) / w + 1) + 1377 * 76`.
3. **Byte-comparison `ioW` fit (`hLctFit`):** discharged from `hFitIO : Fits w (16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5))`.
4. **Closed-form corollaries:**
   - `srcOK_simDeliverCDF_bitLen`: parametric in `(capPrim, capCt, ptBitsOf Pt)`, zero residual
     `hBpt` / `hLct` / `hLctFit` obligations.
   - `deliverEqCtBudget_le_pow30`: at `64 ≤ w ≤ 192`, `ptBitsOf Pt ≤ 512`, `ℓ < 10^6`,
     `capPrim ≤ fig8PrimCap ℓ = 18 * ℓ + 2^23`, and `capCt ≤ 48 * ℓ + 2^25 + 2^16`, the
     per-iteration cost satisfies **`Bpt + Blct ≤ 2 ^ 30`** (`qFuel * (Bpt + Blct) ≤ 2^30 * (q + 2)`,
     64× below `2^36 * (q + 2)` and 4096× below `2^42 * (q + 2)`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open CryptoGames.LibsignalSM (lBlank)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Env Expr Ty Var SMTagDF PtT atomicSig fig8CtT fig8SmIfaceDF)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (mirrorTy simDeliverCDF)

namespace Computational.Proofs.WordRAM.Session.ChallSimDFDeliverDischarge

open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (encode_listBitVec8_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (grpCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst grpOpDomSer grpOpDomSer_bits
  prefixedFlatSer_time_le regQ_ge13 sessDomSer sessDomTy sessDom_tyFlat sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SrcOK)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfSessQueryCode_tight
  dfTightChalWeight primTagXQCap_XQ_le sLayPtK)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8SmOpsShallow smDFPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortSM toDenSM)
open Computational.Proofs.WordRAM.Session.ChallSimDFExprFits (fits_mono')
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerSrcOK (SrcInv SrcPost)
open Computational.Proofs.WordRAM.Session.ChallSimDFMirrorRegime (MirrorRegime)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (smDFSrcSig dfTightQPre)
open Computational.Proofs.WordRAM.Session.ChallSimDFHandlerDeliver (deliverPre deliverPost ptEqTag
  exprWork_lctEqBody_sessDynKit_le srcOK_simDeliverCDF)

/-! ## 1. Tight `.ptEq` query weight under `dfSessQueryCode_tight` -/

private theorem encode_sessOp_ptEq_len :
    (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length ≤ 31 := by
  have h1 : (BitCodec.encode (1 : ℕ)).length ≤ 2 * ReductionDsl.bits 1 + 2 :=
    Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le 1
  have h2 : (BitCodec.encode (4 : ℕ)).length ≤ 2 * ReductionDsl.bits 4 + 2 :=
    Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le 4
  have hb1 : ReductionDsl.bits 1 ≤ 2 := by decide
  have hb4 : ReductionDsl.bits 4 ≤ 4 := by decide
  have hidx : SessionPrim.grpOpList.idxOf ReductionDsl.AtomicGroupOp.ptEq = 4 := by decide
  have heq : (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length =
      (BitCodec.encode (1 : ℕ)).length +
        (BitCodec.encode (SessionPrim.grpOpList.idxOf ReductionDsl.AtomicGroupOp.ptEq)).length := by
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode (SessionPrim.grpOpList.idxOf
      ReductionDsl.AtomicGroupOp.ptEq)).length = _
    rw [List.length_append]
  rw [heq, hidx]
  omega

/-- Wire length of a `ptEq (p₁, p₂)` primitive query on `(sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ)`. -/
theorem ptEq_query_bitLen_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (p₁ p₂ : Pt) :
    (BitCodec.encode
      ((sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (fig8SmDFWireBij ℓ Pt)).toQ
        (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂))).length ≤
      (BitCodec.encode p₁).length + (BitCodec.encode p₂).length + 32 := by
  have hop := encode_sessOp_ptEq_len
  have hpair : (BitCodec.encode (p₁, p₂)).length =
      (BitCodec.encode p₁).length + (BitCodec.encode p₂).length := by
    change (BitCodec.encode p₁ ++ BitCodec.encode p₂).length = _
    exact List.length_append
  have hq : (BitCodec.encode (α := (SessionPrim.sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)
      (.inl ⟨.grp .ptEq, (p₁, p₂)⟩)).length =
      1 + (BitCodec.encode (SessionPrim.SessOp.grp .ptEq)).length +
        (BitCodec.encode (p₁, p₂)).length := by
    change (false :: (BitCodec.encode (SessionPrim.SessOp.grp .ptEq) ++
      BitCodec.encode (p₁, p₂))).length = _
    simp only [List.length_cons, List.length_append]
    omega
  change (BitCodec.encode (α := (SessionPrim.sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)
    (.inl ⟨.grp .ptEq, (p₁, p₂)⟩)).length ≤ _
  rw [hq, hpair]
  omega

/-- Closed `ptEq` per-call query weight `Bpt` using the sharp `sLayPtK .bool = 25` slope. -/
@[expose] def deliverPtEqBound (ptBits capPrim w : ℕ) : ℕ :=
  194 * ptBits + 27 * capPrim + w + 3273

/-- Closed `lctEqBody` per-call pure-op weight `Blct` from stored ciphertext wire cap `capCt`. -/
@[expose] def deliverLctEqBound (capCt w : ℕ) : ℕ :=
  1377 * ((capCt / 9) / w + 1) + 1377 * 76

/-- Sharp `.ptEq` dynamic query weight (`27 * capPrim`, 111× below the generic `3002 * capPrim`). -/
theorem tightW_q_ptEq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (Mm : RAMMacros)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
    (capPrim : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt)
    (p₁ p₂ : Pt) :
    (sessDynKit hw64 hw192 Mm hfin
      (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W.q
      (ptEqTag C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0) (p₁, p₂) ≤
      deliverPtEqBound (ptBitsOf Pt) capPrim w := by
  have hser : (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq).time (p₁, p₂) ≤
      48 * (BitCodec.encode
        ((sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (fig8SmDFWireBij ℓ Pt)).toQ
          (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂))).length + 40 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([false] ++ sessOpTagBits (.grp .ptEq)) (sessDomTy ℓ Pt (.grp .ptEq))
      (sessDom_tyFlat (.grp .ptEq) rfl) (p₁, p₂)
    have hfl : flatTimeConst (sessDomTy ℓ Pt (.grp .ptEq)) [] ≤ 40 := by
      have h1 := navCode_length_le [false]
      have h2 := navCode_length_le [true]
      simp only [sessDomTy, flatTimeConst, List.nil_append, List.length_singleton] at *
      omega
    have hb : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp .ptEq) rfl).bits
        (p₁, p₂) =
        BitCodec.encode
          ((sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (fig8SmDFWireBij ℓ Pt)).toQ
            (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂)) :=
      grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq (p₁, p₂)
    change (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] (.grp .ptEq) rfl).time (p₁, p₂) ≤ _
    rw [← hb]
    exact ht.trans (Nat.add_le_add_left hfl _)
  have hxq := primTagXQCap_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (cap := capPrim)
    (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩)
    (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .ptEq) (grpCod_adm .ptEq) (p₁, p₂)
    (K_cod := 25) (C_ser := 40) (M_q := 48) (by decide)
    (by
      change sLayPtK (ℓ := ℓ) (Pt := Pt) .bool ≤ 25
      simp only [sLayPtK]
      exact le_rfl)
    hser
  have hlen : (BitCodec.encode
      ((sessBaseWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        (fig8SmDFWireBij ℓ Pt)).toQ
        (.inl ⟨.inl (.inl (.inr .ptEq)), rfl⟩) (p₁, p₂))).length ≤
      2 * ptBitsOf Pt + 32 := by
    have h0 := ptEq_query_bitLen_le (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) p₁ p₂
    have hp1 := hPt p₁
    have hp2 := hPt p₂
    omega
  refine hxq.trans ?_
  dsimp only [deliverPtEqBound]
  omega

/-! ## 2. Byte-length extraction from `Fig8C` wire encodings -/

/-- Every byte in the inner wire slice of `c : Fig8C Pt` costs 9 bits in `BitCodec.encode c`. -/
theorem fig8Ct_bytes_len_le_encode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (c : Fig8C Pt) :
    9 * (toDenSM ℓ Pt .ct c).2.2.1.1.length + 1 ≤ (BitCodec.encode c).length := by
  rcases c with ⟨hdr, n, ⟨body, tag⟩, salt⟩
  change 9 * body.length + 1 ≤
    (BitCodec.encode (hdr, n, (body, tag), salt)).length
  have hbv : (BitCodec.encode body).length = 9 * body.length + 1 :=
    encode_listBitVec8_length body
  have hprod : (BitCodec.encode (hdr, n, (body, tag), salt)).length =
      (BitCodec.encode hdr).length + (BitCodec.encode n).length +
        (BitCodec.encode body).length + (BitCodec.encode tag).length +
        (BitCodec.encode salt).length := by
    simp only [BitCodec.encode, List.length_append]
    omega
  omega

/-- Extract `(BitCodec.encode c).length ≤ cap` from `fig8DFChalAnsA` on a `.tr` answer `some c`. -/
theorem encode_len_le_of_fig8DFChalAnsA_tr {ℓ w cap capNat : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {x : ((fig8SmIfaceDF ℓ Pt).dom .tr).denote} {c : Fig8C Pt}
    (h : fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w cap capNat (.inr (.inr .tr)) x (some (toDenSM ℓ Pt .ct c))) :
    (BitCodec.encode c).length ≤ cap := by
  have hw : (BitCodec.encode (some (ReductionDsl.fig8CtOfV (ReductionDsl.fig8CtV (ℓ := ℓ) c)) :
      Option (Fig8C Pt))).length ≤ cap := h.1
  rw [Computational.Proofs.ReductionDsl.Fig8Atomic.fig8CtOfV_fig8CtV (ℓ := ℓ) c] at hw
  have hsome : (BitCodec.encode (some c : Option (Fig8C Pt))).length =
      (BitCodec.encode c).length + 1 := rfl
  omega

/-- Extract `9 * body.length + 1 ≤ Lq` directly from `dfTightQPre Lq .dl (p, toDenSM ℓ Pt .ct c) ()`. -/
theorem fig8Ct_bytes_len_le_of_dlQPre {ℓ Lq : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (p : Bool) (c : Fig8C Pt)
    (hq : dfTightQPre Lq .dl (p, toDenSM ℓ Pt .ct c) ()) :
    (toDenSM ℓ Pt .ct c).2.2.1.1.length ≤ Lq / 9 := by
  have hct : 9 * (toDenSM ℓ Pt .ct c).2.2.1.1.length + 1 ≤ (BitCodec.encode c).length :=
    fig8Ct_bytes_len_le_encode (ℓ := ℓ) c
  have hround : ReductionDsl.fig8CtOfV (toDenSM ℓ Pt .ct c) = c :=
    Computational.Proofs.ReductionDsl.Fig8Atomic.fig8CtOfV_fig8CtV (ℓ := ℓ) c
  have hlen : (BitCodec.encode c).length ≤
      (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ .dl (p, toDenSM ℓ Pt .ct c)) :
        (SessionPrim.sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length := by
    dsimp only [fig8SmDFWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fig8DFToQ]
    rw [hround]
    simp only [BitCodec.encode, List.length_cons, List.length_append]
    omega
  have hq' : (BitCodec.encode (.inr ((fig8SmDFWireBij ℓ Pt).toQ .dl (p, toDenSM ℓ Pt .ct c)) :
      (SessionPrim.sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length ≤ Lq := hq
  omega

/-! ## 3. Closed-form handler 3 (`simDeliverCDF`) `SrcOK` & concrete ceiling -/

/-- **Closed-form handler 3 (`simDeliverCDF`) `SrcOK` (`qFuel ≤ q + 2`).**
Discharges ALL three `eqCt` hypotheses (`hBpt`, `hLct`, `hLctFit`) from:
- `hPt`: `∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt`,
- `hCtLen`: `∀ c, CtOK c → (BitCodec.encode c).length ≤ capCt` (satisfied directly by
  `encode_len_le_of_fig8DFChalAnsA_tr` / `_ch` for ciphertexts generated by `.tr` and `.ch`),
- `hFitIO`: single word-size check `Fits w (16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5))`. -/
theorem srcOK_simDeliverCDF_bitLen {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (idOf : Party → IdentityKey)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (Mm : RAMMacros)
    {A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))}
    (hfin : GsuppFiniteAll (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)) A)
    (capPrim : ℕ) (capTag : SMTagDF → ℕ) {cap : ℕ} (capNat capCt : ℕ)
    (hAimp : ∀ x y, A (.inr (.inr SMTagDF.dl)) x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat (.inr (.inr SMTagDF.dl)) x y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ ptBitsOf Pt)
    (MsgOK : (LibsignalMsgPublicPart × Plain ℓ) → Prop) (CtOK : Fig8C Pt → Prop)
    (hCtLen : ∀ c, CtOK c → (BitCodec.encode c).length ≤ capCt)
    {q qep qFuel n Lq : ℕ} (hqF : qFuel ≤ q + 2)
    (hReg : MirrorRegime w q qep capNat)
    (hFitIO : Fits w (16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5)))
    {Γ : List (Ty (smDFSrcSig ℓ Pt))}
    (sv : Var Γ mirrorTy)
    (av : Var Γ (.prod .bool (.base .ct))) :
    SrcOK K decT hw0 (aEnc ℓ Pt) A
      (sessDynKit hw64 hw192 Mm hfin
        (dfSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 capPrim capTag capNat)).W
      (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam)
      (SrcInv (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (deliverPre idOf MsgOK CtOK capNat qep qFuel n Lq sv av))
      (simDeliverCDF
        (Key := Unit) (St := Fig8St Pt) (St₂ := Unit)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (RCoins := Unit)
        (C := Fig8C Pt)
        (init := fun _ _ => none) (send := fun _ _ _ => none) (receive := fun _ _ _ => none)
        (eqMsg := @BEq.beq (LibsignalMsgPublicPart × Plain ℓ) instBEqOfDecidableEq)
        (eqCt := @BEq.beq (Fig8C Pt) instBEqOfDecidableEq)
        (blank := lBlank ℓ) (injOK := fun _ => true) (stOK := fun _ _ => true)
        (φ := fun _ => none)
        qFuel
        (.var sv : Expr (fig8SmOpsShallow ℓ Pt) Γ mirrorTy)
        (.var av : Expr (fig8SmOpsShallow ℓ Pt) Γ (.prod .bool (.base .ct))))
      (SrcPost (fSortSM ℓ Pt) (toDenSM ℓ Pt)
        (deliverPre idOf MsgOK CtOK capNat qep qFuel n Lq sv av)
        (deliverPost A MsgOK CtOK capNat qep qFuel n av))
      (97 * Lq + dfTightChalWeight w capTag .dl +
        qFuel * (deliverPtEqBound (ptBitsOf Pt) capPrim w + deliverLctEqBound capCt w)) := by
  refine srcOK_simDeliverCDF idOf hw64 hw192 hw0 Mm hfin capPrim capTag capNat hAimp
    MsgOK CtOK hqF hReg ?_ ?_ ?_ sv av
  · intro p₁ p₂
    exact tightW_q_ptEq_le hw64 hw192 hw0 Mm hfin capPrim capTag capNat hPt p₁ p₂
  · intro rCt c aux hct
    have h1 : 9 * (toDenSM ℓ Pt .ct rCt).2.2.1.1.length + 1 ≤ (BitCodec.encode rCt).length :=
      fig8Ct_bytes_len_le_encode (ℓ := ℓ) rCt
    have h2 : (BitCodec.encode rCt).length ≤ capCt := hCtLen rCt hct
    have hL : (toDenSM ℓ Pt .ct rCt).2.2.1.1.length ≤ capCt / 9 := by omega
    exact exprWork_lctEqBody_sessDynKit_le C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
      (hw64 := hw64) (hw192 := hw192) Mm hfin
      (dfSessQueryCode_tight w hw0 capPrim capTag capNat)
      (toDenSM ℓ Pt .ct rCt) (toDenSM ℓ Pt .ct c) aux hL
  · intro rCt c p hct hq
    have h1 : 9 * (toDenSM ℓ Pt .ct rCt).2.2.1.1.length + 1 ≤ (BitCodec.encode rCt).length :=
      fig8Ct_bytes_len_le_encode (ℓ := ℓ) rCt
    have h2 : (BitCodec.encode rCt).length ≤ capCt := hCtLen rCt hct
    have hr : (toDenSM ℓ Pt .ct rCt).2.2.1.1.length ≤ capCt / 9 := by omega
    have hc : (toDenSM ℓ Pt .ct c).2.2.1.1.length ≤ Lq / 9 :=
      fig8Ct_bytes_len_le_of_dlQPre p c hq
    have hdiv1 : ((toDenSM ℓ Pt .ct rCt).2.2.1.1.length + 31) / 32 ≤ (capCt / 9 + 31) / 32 :=
      Nat.div_le_div_right (by omega)
    have hdiv2 : ((toDenSM ℓ Pt .ct c).2.2.1.1.length + 31) / 32 ≤ (Lq / 9 + 31) / 32 :=
      Nat.div_le_div_right (by omega)
    exact fits_mono' (Nat.mul_le_mul_left (16 * w) (by omega)) hFitIO

/-- Under the standard session regime (`64 ≤ w ≤ 192`, `ptBits ≤ 512`, `ℓ < 10^6`,
`capPrim ≤ fig8PrimCap ℓ = 18 * ℓ + 2^23`, `capCt ≤ 48 * ℓ + 2^25 + 2^16`), one `eqCt` check inside
`mInTransitE` costs at most `2 ^ 30` (so `qFuel * (Bpt + Blct) ≤ 2^30 * (q + 2)`, 64× under
`2^36 * (q + 2)` and 4096× under `2^42 * (q + 2)`). -/
theorem deliverEqCtBudget_le_pow30 {w ℓ ptBits capPrim capCt : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hpt : ptBits ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hprim : capPrim ≤ fig8PrimCap ℓ) (hct : capCt ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) :
    deliverPtEqBound ptBits capPrim w + deliverLctEqBound capCt w ≤ 2 ^ 30 := by
  dsimp only [deliverPtEqBound, deliverLctEqBound, fig8PrimCap] at *
  have hd1 : (capCt / 9) / w ≤ (capCt / 9) / 64 := Nat.div_le_div_left hw64 (by decide)
  have hd2 : (capCt / 9) / 64 ≤ ((48 * 10 ^ 6 + 2 ^ 25 + 2 ^ 16) / 9) / 64 :=
    Nat.div_le_div_right (Nat.div_le_div_right (by omega))
  omega

/-- Word-fit witness helper for `hFitIO` at arbitrary `64 ≤ w ≤ 192` (covers BOTH Regime A
`w = 64, n = 2^20` AND Regime B `w = 192, n = 2^130`): `16 * 192 / 288 < 11`. -/
theorem deliverFitIO_of_fits {w capCt Lq : ℕ} (hw192 : w ≤ 192)
    (hfit : Fits w (11 * (capCt + Lq) + 21504)) :
    Fits w (16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5)) := by
  have hm1 : 16 * w * ((capCt / 9 + 31) / 32 + (Lq / 9 + 31) / 32 + 5) ≤
      3072 * (capCt / 288 + Lq / 288 + 7) := by
    have hq1 : (capCt / 9 + 31) / 32 ≤ capCt / 288 + 1 := by omega
    have hq2 : (Lq / 9 + 31) / 32 ≤ Lq / 288 + 1 := by omega
    have h1 : 16 * w ≤ 3072 := by omega
    exact (Nat.mul_le_mul_left (16 * w) (by omega)).trans (Nat.mul_le_mul_right _ h1)
  have hm2 : 3072 * (capCt / 288 + Lq / 288 + 7) ≤ 11 * (capCt + Lq) + 21504 := by omega
  exact fits_mono' (hm1.trans hm2) hfit

end Computational.Proofs.WordRAM.Session.ChallSimDFDeliverDischarge
