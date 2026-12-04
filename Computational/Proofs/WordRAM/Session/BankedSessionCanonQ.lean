/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionCanonBase -- proof-setup: allow-public-import PrimClampOKC, QueryCodeClampOKOn, QueryCodeCanonOn appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt -- proof-setup: allow-public-import sessRestReSampFn, sessRestReSampWireBij, withBaseSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile -- proof-setup: allow-public-import extractPtPrfBaseWireBij appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim -- proof-setup: allow-public-import spkPureRestQueryCode, sessRest_ptPrf_adm appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib -- proof-setup: allow-public-import sessBasePtPrfQueryCodeTight, sessCoinBaseQueryCodeTight appear in public signatures
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.WordRAM.Compile.LenGuard
import Computational.Proofs.WordRAM.Compile.PqQueryCodes
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Session `QueryCodeCanonOn`, `QueryCodeClampOKOn`, & `stageQBufOK` / `coinQBufOK` Bridges (`BankedSessionCanonQ`)

**Not trusted.** Instantiates `BankedSessionCanonBase` across all 10 `QueryCode` tables used in
Session slices `s1`, `s3`, and `s4`, plus `stageQBufOK` / `coinQBufOK` and `advQuerySitesAux`
helper lemmas:

1. **Tag-Level `PrimClampOKC` + `PrimCanonC` Specializations (`§1`)**:
   * `sessTag_primCanonClamp_at_cap`, `sessTag_primCanonClamp_capNat_tight`,
     `nativeQueryPrimCanonNPt_cap`, and `nativeQueryPrimCanonNPt`.
2. **Clamping Maps & `A₀` Answer-Length Predicates (`FsG`, `Fig8G`, `Fig8DFG`) (`§2`)**:
   * `fsAnsA₀_opCap` / `fsClampFn`, `fig8AnsA₀_opCap` / `fig8ClampFn`, `dfAnsA₀_opCap` / `dfClampFn`
     and their `A₀ → A ∘ clamp` + non-challenger `id` / `↔` properties.
3. **All 10 Session `QueryCodeCanonOn` & `QueryCodeClampOKOn` Instances (`§3`)**:
   * `ckaSessQueryCode_opCap_canonOn`, `prngSessQueryCode_opCap_canonOn`
   * `fsSessQueryCode_opCap_clampOKOn` / `fsSessQueryCode_opCap_canonOn`
   * `f8SessQueryCode_opCap_clampOKOn` / `f8SessQueryCode_opCap_canonOn`
   * `dfSessQueryCode_opCap_clampOKOn` / `dfSessQueryCode_opCap_canonOn`
   * `f8SessQueryCodeAll_opCap_clampOKOn` / `f8SessQueryCodeAll_opCap_canonOn`
   * `dfSessQueryCodeAll_opCap_clampOKOn` / `dfSessQueryCodeAll_opCap_canonOn`
   * `sessBasePtPrfQueryCodeTight_canonOn`, `sessCoinBaseQueryCodeTight_canonOn`,
     `spkPureRestQueryCode_canonOn`
4. **`stageQBufOK`, `coinQBufOK`, & `advQuerySitesAux_length_le` Bridges (`§4`)**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.BankedSessionCanonQ

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG PtPrfG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMInstr RAMMacros
  packBits)
open _root_.ReductionDsl (BV256 Comp FSAEADTag Iface Ops PK PlainT PtT SMTag SMTagDF Ty
  atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface extractPtPrfBaseIface fig8CtOfV fig8CtT
  fig8SmIface fig8SmIfaceDF fig8StT fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT
  fsaeadHeaderIface lctOfV lctT lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessIface)
open Computational.Proofs.WordRAM.Compile.CanonQueries (PrimCanonC QueryCodeCanonOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW numRegs regFp wireSpec)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardOK)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain lawful_sessPrimQuery)
open Computational.Proofs.WordRAM.Link.BankedChainStages (stageQBufOK)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm
  fsaeadHeaderCod_adm grpCod_adm grpCod_layEnc prngCod_adm sLay_ckaSt_layEnc
  sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc
  sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc spqrCod_adm spqrCod_layEnc symCod_adm
  symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (layNoNatTag_sLayPt ptBitsOf sLayPt
  sLayPtDesCode sLayPtDesCode_length sLayPtDesLen sLayPt_desFOKN_of_fits sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr
  curveOpDomSer curveOpDomSer_bits extractPtPrfChalSer extractPtPrfChalSer_bits
  extractPtPrfChalSer_bits_inr fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr grpOpDomSer
  grpOpDomSer_bits layNoNatTag lawful_wireBij_domCodec prngChalSer prngChalSer_bits_inr
  ptDecDomSer ptDecDomSer_bits ptEncDomSer ptEncDomSer_bits regQ_ge13 samplePtDomSer
  samplePtDomSer_bits spqrFlatOpDomSer spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonBase (dfChalQC_cr_canonClamp
  f8ChalQC_cr_canonClamp primCanonC_mono_time qfree_pqLenGuardBlk queryPrimCanonClamp_cap)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (PrimClampOKC
  PrimClampOKC.mono_time QueryCodeClampOKOn)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (clampCr clampNat clampNat_eq_self
  fig8CapNat fig8Cod_adm_ne_cr fig8DFCod_adm_ne_cr fsCapNat layEnc_clampNat_length_le
  natLeavesLt_clampNat sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap sLayPt_desFOKN_clamp
  valFitsW_clampNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (cka_primAdd_domain prng_primAdd_domain
  sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaG_sigma_split fig8DFG_sigma_split
  fig8G_sigma_split fsG_sigma_split mkSessQueryCodeOfChal pqLenGuardBlk_sessWireAnsA_ok
  primAddAnsBits prngG_sigma_split reSampQC sessFlatTag sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8ChalQC_tight fsChalQC_tight
  mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap ndesTD65 ndesTD65_mono sLayPt_desFOKN_clamp_tight
  tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd fig8DFToQ
  fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (sessBaseReSampFn sessBaseReSampWireBij
  sessCoinBaseIface sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinBaseWireBij
  sessRestReSampFn sessRestReSampWireBij withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaSessQueryCode_opCap
  dfChalAnsA_opCap dfChalQC_tight dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8ChalQC_tight35
  f8SessQueryCodeAll_opCap f8SessQueryCode_opCap fig8ChalAnsA_opCap fsChalAnsA_opCap
  fsSessQueryCode_opCap mkSessQueryCodeAll_opCap mkSessQueryCodeOfChal_opCap prngChalAnsA_opCap
  prngSessQueryCode_opCap sessAnsPred_opCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkCompile (extractPtPrfBaseWireBij ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (sessRest_ptPrf_adm
  sessRest_ptPrf_pair_split spkPureRestQueryCode)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (sessBasePtPrfAnsPredTight
  sessBasePtPrfCapTight sessBasePtPrfCapTight_le sessBasePtPrfQueryCodeTight
  sessCoinBaseAnsPredTight sessCoinBaseCapTight sessCoinBaseCapTight_le
  sessCoinBaseQueryCodeTight spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry sessBasePtPrf_adm
  sessBasePtPrf_pair_split sessCoinBase_adm sessCoinBase_pair_split)

/-! ## §1. Tag-Level `PrimClampOKC` + `PrimCanonC` Specializations -/

section TagSpecializations

/-- Tag-local `PrimClampOKC` + `PrimCanonC` on `sLayPtDesCode` evaluating `ndesTD` at `cap`. -/
theorem sessTag_primCanonClamp_at_cap {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : (g' : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag) →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hAg : ∀ x y, A g x y ↔ sessWireAnsA hI cap g x y)
    (hA₀g : ∀ x y, A₀ g x y ↔ sessWireAnsA hI cap g x y)
    (hClampId : ∀ x y, clampFn g x y = y)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hno : layNoNatTag
      (sLay ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) =
      true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap + 12) ∧
    ∀ P Q qBufOK,
      (∀ x, Q g x →
        qBufOK (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
      PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) A
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
          (sLayPtDesCode w hw0 (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
        ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw0 (J_base.cod g) (adm_noTbl _ ha) + 12) 1
        (d := J_re.dom g) (u := J_re.cod g)
        (fun _ => Comp.query (I := J_re) g (.var .zero))
        (fun x =>
          let Lx := (BitCodec.encode (B.toQ g x)).length + cap
          2 * (5 + S0.time x + 5) + Lx + 4 +
            ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap + 12) := by
  intro J_base B J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hnoPt : layNoNatTag (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) = true :=
    (layNoNatTag_sLayPt (J_base.cod g) (adm_noTbl _ ha)).trans hno
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  exact queryPrimCanonClamp_cap
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
    (A := A) (A₀ := A₀) (A_g := sessWireAnsA hI cap) (clampTag := clampFn) (capAns := fun _ => cap)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) v ∧
        Fits w bs.length)
    hw0 (g : J_re.Tag) (fun _ y => y) hClampId hA₀g
    (fun x y hy => ⟨(hA₀g x y).mpr ((hAg x y).mp hy), rfl⟩)
    (fun x y hy0 => (hAg x y).mpr ((hA₀g x y).mp hy0))
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCode_length w hw0 (J_base.cod g) (adm_noTbl _ ha))
    (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
        n = (BitCodec.encode (B.toQ g x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI RAMMacros.none p o hblk)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw0 hPt (J_base.cod g) ha hnoPt RAMMacros.none p o hb hblk)
    (fun x y hy0 => by
      have hyw := (hA₀g x y).mp hy0
      exact ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
        ⟨(hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) (adm_noTbl _ ha) y).symm,
         fits_mono hyw hcap⟩,
        hyw,
        sessWire_pair_split hSplitW hI g x y⟩)
    (fun x y hy0 => by
      have hyw := (hA₀g x y).mp hy0
      have hsp := sessWire_pair_split hSplitW hI g x y
      change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
        (BitCodec.encode (B.toQ g x)).length + cap
      rw [hsp, List.length_append]
      exact Nat.add_le_add_left hyw _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w)

/-- Tag-local `PrimClampOKC` + `PrimCanonC` on `sLayPtDesCodeCap` with `ndesTD65` on list-free
challenger tags and `ndesTD` on list-bearing challenger tags. -/
theorem sessTag_primCanonClamp_capNat_tight {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hcap : Fits w cap)
    (hcapNat : Fits w capNat) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : (g' : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag) →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote}
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (ha : adm ℓ Pt ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) = true)
    (hAg : ∀ x y, A g x y ↔
      sessWireAnsA hI cap g x y ∧
        ValFitsW w (aEnc ℓ Pt) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y ∧
        NatLeavesLt (capNat + 1) ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) y)
    (hA₀g : ∀ x y, A₀ g x y ↔ sessWireAnsA hI cap g x y)
    (hClampEq : ∀ x y,
      clampFn g x y = clampNat capNat ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g)
        (adm_noTbl _ ha) y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g) [])
    (hbits : ∀ x, S0.bits x =
      BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x))
    (hlay : ∀ x y,
      primAddAnsBits
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)
          ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd g x y) =
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt
            ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g) (adm_noTbl _ ha)) y) :
    let J_base := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let J_re := reSampI J_base (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    let tDes := if tyNoList (J_base.cod g) = true then
        ndesTD65 (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
      else
        ndesTD (sLayPt ℓ Pt (J_base.cod g) (adm_noTbl _ ha)) w cap
    PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
      (d := J_re.dom g) (u := J_re.cod g)
      (fun _ => Comp.query (I := J_re) g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (B.toQ g x)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12) ∧
    ∀ P Q qBufOK,
      (∀ x, Q g x →
        qBufOK (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
      PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) A
        (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
          (sLayPtDesCodeCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha)) (5 + S0.len + 5) 5)
        ((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat (J_base.cod g) (adm_noTbl _ ha) + 12) 1
        (d := J_re.dom g) (u := J_re.cod g)
        (fun _ => Comp.query (I := J_re) g (.var .zero))
        (fun x =>
          let Lx := (BitCodec.encode (B.toQ g x)).length + cap
          2 * (5 + S0.time x + 5) + Lx + 4 + tDes + 12) := by
  intro J_base B J_re BR tDes
  let _ := BR.domCodec
  let _ := BR.pairCodec
  let hnt := adm_noTbl (J_base.cod g) ha
  have hlayPt : ∀ x y,
      primAddAnsBits (B.toQ g x) (B.ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y :=
    fun x y => (hlay x y).trans (sLayPt_layEnc_eq_sLay (J_base.cod g) hnt y).symm
  have hdec : ∀ x : (J_re.dom g).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(g : J_re.Tag), x⟩ : Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(g : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hLawful ⟨(g : J_re.Tag), x⟩ []
  have hImp : ∀ x y, A g x y → A₀ g x y ∧ clampNat capNat (J_base.cod g) hnt y = y :=
    fun x y hy =>
      let ⟨hy0, _, hnl'⟩ := (hAg x y).mp hy
      ⟨(hA₀g x y).mpr hy0, clampNat_eq_self (J_base.cod g) hnt y hnl'⟩
  have hClp : ∀ x y, A₀ g x y → A g x (clampNat capNat (J_base.cod g) hnt y) := by
    intro x y hy0
    have hyw := (hA₀g x y).mp hy0
    refine (hAg x (clampNat capNat (J_base.cod g) hnt y)).mpr ⟨?_, ?_, ?_⟩
    · dsimp only [sessWireAnsA] at hyw ⊢
      rw [hlayPt x (clampNat capNat (J_base.cod g) hnt y)]
      rw [hlayPt x y] at hyw
      exact le_trans (layEnc_clampNat_length_le (J_base.cod g) hnt y) hyw
    · have hfit : Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y).length := by
        dsimp only [sessWireAnsA] at hyw
        rw [hlayPt x y] at hyw
        exact fits_mono hyw hcap
      exact valFitsW_clampNat hcapNat (J_base.cod g) hnt y hfit
    · exact natLeavesLt_clampNat capNat (J_base.cod g) hnt y
  by_cases hnl : tyNoList (J_base.cod g) = true
  · dsimp only [tDes]
    simp only [hnl, ↓reduceIte]
    exact queryPrimCanonClamp_cap
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (A := A) (A₀ := A₀) (A_g := sessWireAnsA hI cap) (clampTag := clampFn) (capAns := fun _ => cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
      (In := fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
        Fits w bs.length ∧
        v = clampNat capNat (J_base.cod g) hnt y)
      hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y) hClampEq hA₀g hImp hClp
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
      (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
      (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
      (fun n ws x ⟨hws, hn⟩ => by
        change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
          n = (BitCodec.encode (B.toQ g x)).length
        rw [← hbits x]; exact ⟨hws, hn⟩)
      hdec
      (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI RAMMacros.none p o hblk)
      (fun p o hb hblk =>
        sLayPt_desFOKN_clamp_tight hw0 hcapNat hPt (J_base.cod g) ha hnl RAMMacros.none p o hb hblk)
      (fun x y hy0 => by
        have hyw := (hA₀g x y).mp hy0
        exact ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
          ⟨y, hlayPt x y, fits_mono hyw hcap, rfl⟩,
          hyw,
          sessWire_pair_split hSplitW hI g x y⟩)
      (fun x y hy0 => by
        have hyw := (hA₀g x y).mp hy0
        have hsp := sessWire_pair_split hSplitW hI g x y
        change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
          (BitCodec.encode (B.toQ g x)).length + cap
        rw [hsp, List.length_append]
        exact Nat.add_le_add_left hyw _)
      (fun _ _ _ => le_rfl)
      (ndesTD65_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)
  · dsimp only [tDes]
    simp only [hnl, Bool.false_eq_true, ↓reduceIte]
    exact queryPrimCanonClamp_cap
      (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (A := A) (A₀ := A₀) (A_g := sessWireAnsA hI cap) (clampTag := clampFn) (capAns := fun _ => cap)
      (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
      (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
      (In := fun bs v => ∃ y,
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (J_base.cod g) hnt) y ∧
        Fits w bs.length ∧
        v = clampNat capNat (J_base.cod g) hnt y)
      hw0 (g : J_re.Tag) (fun _ y => clampNat capNat (J_base.cod g) hnt y) hClampEq hA₀g hImp hClp
      (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
      (sLayPtDesCodeCap_length w hw0 capNat (J_base.cod g) hnt)
      (qfree_pqLenGuardBlk cap) (by decide) serKeepN_regFp_regQ rfl
      (fun p o hb hblk => nwSer_serFOK hw0 regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
      (fun n ws x ⟨hws, hn⟩ => by
        change ws = packBits w (BitCodec.encode (B.toQ g x)) ∧
          n = (BitCodec.encode (B.toQ g x)).length
        rw [← hbits x]; exact ⟨hws, hn⟩)
      hdec
      (fun p o hblk => pqLenGuardBlk_sessWireAnsA_ok hw0 hcap hSplitW hI RAMMacros.none p o hblk)
      (fun p o hb hblk =>
        sLayPt_desFOKN_clamp hw0 hcapNat hPt (J_base.cod g) ha RAMMacros.none p o hb hblk)
      (fun x y hy0 => by
        have hyw := (hA₀g x y).mp hy0
        exact ⟨primAddAnsBits (B.toQ g x) (B.ansFwd g x y),
          ⟨y, hlayPt x y, fits_mono hyw hcap, rfl⟩,
          hyw,
          sessWire_pair_split hSplitW hI g x y⟩)
      (fun x y hy0 => by
        have hyw := (hA₀g x y).mp hy0
        have hsp := sessWire_pair_split hSplitW hI g x y
        change (B.pairCodec.encode ⟨⟨g, x⟩, y⟩).length ≤
          (BitCodec.encode (B.toQ g x)).length + cap
        rw [hsp, List.length_append]
        exact Nat.add_le_add_left hyw _)
      (fun _ _ _ => le_rfl)
      (ndesTD_mono (sLayPt ℓ Pt (J_base.cod g) hnt) w)

/-- Point-width-polymorphic `PrimCanonC` with per-tag `capf : I.Tag → ℕ` and sharp `ndesTD … (capf g)`. -/
theorem nativeQueryPrimCanonNPt_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} (hw : 0 < w)
    (capf : I.Tag → ℕ) (g : I.Tag) (hcap : Fits w (capf g))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y)
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g' : I.Tag, (I.dom g').denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    (hBuf : ∀ x, Q g x →
      qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) :
    PrimCanonC (O := O) P Q qBufOK w (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
          capf g')
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capf g))
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12) := by
  let A : AnsPred I := fun g' _ y =>
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
      capf g'
  let A_g : AnsPred I := fun g' _ y =>
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
      capf g
  exact (queryPrimCanonClamp_cap (O := O) (A := A) (A₀ := A) (A_g := A_g)
    (clampTag := fun _ _ y => y) (capAns := fun _ => capf g)
    (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v =>
      bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) v ∧
        Fits w bs.length)
    hw g (fun _ y => y) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
    (fun _ _ hy => ⟨hy, rfl⟩) (fun _ _ hy => hy)
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length (capf g))
    (sLayPtDesCode_length w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)))
    (qfree_pqLenGuardBlk (capf g)) (by decide) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOK hw regQ_ge13 S0 RAMMacros.none p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by rw [hbits x] at hws hn; exact ⟨hws, hn⟩)
    hdec
    (fun _ _ hblk =>
      lenGuardOK
        (fun g' _ y =>
          (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length)
        (fun _ _ _ => Iff.rfl)
        (fun g' x y => by rw [hsplit g' x y, List.length_append])
        hcap hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩)
    (fun p o hb hblk => sLayPt_desFOKN_of_fits hw hPt (I.cod g) (hadm g) hno RAMMacros.none p o hb hblk)
    (fun x y hy =>
      ⟨layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y,
       ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
    (fun x y hy => by
      rw [hsplit g x y, List.length_append]
      exact Nat.add_le_add_left hy _)
    (fun _ _ _ => le_rfl)
    (ndesTD_mono (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w)).2 P Q qBufOK hBuf

/-- Point-width-polymorphic `PrimCanonC` with uniform `cap` and `ndesTD … Lx` (for `spkPureRestQueryCode`). -/
theorem nativeQueryPrimCanonNPt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w cap : ℕ} (hw : 0 < w) (hcap : Fits w cap)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true) (g : I.Tag)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g) [])
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y)
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Q : ∀ g' : I.Tag, (I.dom g').denote → Prop} {qBufOK : ℕ → List Bool → Prop}
    (hBuf : ∀ x, Q g x →
      qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec I).Domain))) :
    PrimCanonC (O := O) P Q qBufOK w (aEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ cap)
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + cap
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w Lx + 12) :=
  primCanonC_mono_time
    (nativeQueryPrimCanonNPt_cap (O := O) (I := I) hw (fun _ => cap) g hcap hPt hadm hno S0 hbits
      hdec hsplit hBuf)
    (fun x => by
      dsimp only
      have hm := ndesTD_mono (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w
        (Nat.le_add_left cap (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length)
      omega)

end TagSpecializations

/-! ## §2. Clamping Maps & `A₀` Answer-Length Predicates (`FsG`, `Fig8G`, `Fig8DFG`) -/

section ClampingDefs

/-- Non-challenger tag predicate (`true` on `.inl _` and `.inr (.inl _)`, `false` on `.inr (.inr _)`). -/
@[expose] def isNonChalTag {α β γ : Type} : α ⊕ β ⊕ γ → Prop
  | .inr (.inr _) => False
  | _ => True

/-- Unclamped length-only `AnsPred` on `FsG Pt ℓ` (`capOp` on primitives, `capTag` on challenger). -/
@[expose] def fsAnsA₀_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ) :
    AnsPred (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  sessAnsPred_opCap (fsaeadHeaderWireBij ℓ Pt) capOp
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)

/-- Tag-wise clamping function on `FsG Pt ℓ` (`clampNat capNat` on `.inr (.inr g₀)`, `id` elsewhere). -/
@[expose] def fsClampFn {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capNat : ℕ) :
    (g : (reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).Tag) →
      ((reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).dom g).denote →
      ((reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).cod g).denote →
      ((reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)).cod g).denote
  | .inr (.inr g₀), _, y =>
      clampNat capNat ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀)) y
  | .inl _, _, y => y
  | .inr (.inl _), _, y => y

/-- Unclamped length-only `AnsPred` on `Fig8G Pt ℓ`. -/
@[expose] def fig8AnsA₀_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmWireBij ℓ Pt) capOp
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)

/-- Tag-wise clamping function on `Fig8G Pt ℓ` (`clampCr` on `.cr`, `clampNat` on `.tr/.ch/.dl/.ij`,
`id` on primitive/sampler tags). -/
@[expose] def fig8ClampFn {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capNat : ℕ) :
    (g : (reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).Tag) →
      ((reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).dom g).denote →
      ((reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).cod g).denote →
      ((reSampI
        (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)).cod g).denote
  | .inr (.inr .tr), _, y =>
      clampNat capNat ((fig8SmIface ℓ Pt).cod .tr) (adm_noTbl _ (fig8Cod_adm_ne_cr .tr (by decide))) y
  | .inr (.inr .ch), _, y =>
      clampNat capNat ((fig8SmIface ℓ Pt).cod .ch) (adm_noTbl _ (fig8Cod_adm_ne_cr .ch (by decide))) y
  | .inr (.inr .dl), _, y =>
      clampNat capNat ((fig8SmIface ℓ Pt).cod .dl) (adm_noTbl _ (fig8Cod_adm_ne_cr .dl (by decide))) y
  | .inr (.inr .ij), _, y =>
      clampNat capNat ((fig8SmIface ℓ Pt).cod .ij) (adm_noTbl _ (fig8Cod_adm_ne_cr .ij (by decide))) y
  | .inr (.inr .cr), _, y => clampCr capNat y
  | .inl _, _, y => y
  | .inr (.inl _), _, y => y

/-- Unclamped length-only `AnsPred` on `Fig8DFG Pt ℓ`. -/
@[expose] def dfAnsA₀_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmDFWireBij ℓ Pt) capOp
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)

/-- Tag-wise clamping function on `Fig8DFG Pt ℓ`. -/
@[expose] def dfClampFn {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w) (capNat : ℕ) :
    (g : (reSampI
        (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).Tag) →
      ((reSampI
        (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).dom g).denote →
      ((reSampI
        (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).cod g).denote →
      ((reSampI
        (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)).cod g).denote
  | .inr (.inr .tr), _, y =>
      clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .tr) (adm_noTbl _ (fig8DFCod_adm_ne_cr .tr (by decide))) y
  | .inr (.inr .ch), _, y =>
      clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .ch) (adm_noTbl _ (fig8DFCod_adm_ne_cr .ch (by decide))) y
  | .inr (.inr .dl), _, y =>
      clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .dl) (adm_noTbl _ (fig8DFCod_adm_ne_cr .dl (by decide))) y
  | .inr (.inr .ij), _, y =>
      clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .ij) (adm_noTbl _ (fig8DFCod_adm_ne_cr .ij (by decide))) y
  | .inr (.inr .df), _, y =>
      clampNat capNat ((fig8SmIfaceDF ℓ Pt).cod .df) (adm_noTbl _ (fig8DFCod_adm_ne_cr .df (by decide))) y
  | .inr (.inr .cr), _, y => clampCr capNat y
  | .inl _, _, y => y
  | .inr (.inl _), _, y => y

theorem fsAnsA₀_eq_on_nonChal {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fsAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) capOp capTag g x y ↔
      fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w capOp capTag capNat g x y := by
  rcases g with _ | (_ | _)
  · rfl
  · rfl
  · exact False.elim hg

theorem fsClampFn_eq_on_nonChal {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw0 : 0 < w)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fsClampFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 capNat g x y = y := by
  rcases g with _ | (_ | _)
  · rfl
  · rfl
  · exact False.elim hg

theorem fig8AnsA₀_eq_on_nonChal {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capTag : SMTag → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fig8AnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) capOp capTag g x y ↔
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w capOp capTag capNat g x y := by
  rcases g with _ | (_ | _)
  · rfl
  · rfl
  · exact False.elim hg

theorem fig8ClampFn_eq_on_nonChal {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w)
    (g : (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    fig8ClampFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 capNat g x y = y := by
  rcases g with _ | (_ | _)
  · rfl
  · rfl
  · exact False.elim hg

theorem dfAnsA₀_eq_on_nonChal {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    dfAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) capOp capTag g x y ↔
      dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w capOp capTag capNat g x y := by
  rcases g with _ | (_ | _)
  · rfl
  · rfl
  · exact False.elim hg

theorem dfClampFn_eq_on_nonChal {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} (hw0 : 0 < w)
    (g : (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)).Tag)
    (x : _) (y : _) (hg : isNonChalTag g) :
    dfClampFn (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hw0 capNat g x y = y := by
  rcases g with _ | (_ | _)
  · rfl
  · rfl
  · exact False.elim hg

end ClampingDefs

/-! ## §3. All 10 Session `QueryCodeCanonOn` & `QueryCodeClampOKOn` Instances -/

section QueryCodes

private theorem sessAnsPred_opCap_prim_iff_local {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x : _) (y : _) (o : SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g = some o) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g x y ↔
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (capOp o) g x y := by
  rcases g with g₁ | (g₂ | g₀)
  · dsimp only [sessAnsPred_opCap]; rw [ho]
  · rcases g₂ with ⟨s, hs⟩
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · dsimp only [sessOpOfBaseTag] at ho
      injection ho with hEq; subst hEq; rfl
  · cases ho

private theorem fsHdrAns_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  rcases g₀ with _ | _ | _ | _ | _ | _
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
      (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
      (sLay_lct_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV
      (sLay_fsSendSt_layEnc _) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod fsSendStT fsRecvStT)
      (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
      (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
      (fun ⟨ss, rs⟩ => by
        rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT))
      _ (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT))
      _ (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm

private theorem fig8SmAns_layEnc_ne_cr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt g₀ x)) (fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  cases g₀ with
  | tr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | dl => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | ij => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | cr => exact absurd rfl hne

private theorem fig8SmDFAns_layEnc_ne_cr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
        (.inr (fig8DFToQ ℓ Pt g₀ x)) (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]; rfl
  cases g₀ with
  | tr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | ch => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV
      (sLay_fig8Ct_layEnc _) y).symm
  | dl => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | ij => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | df => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
      (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
      (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
        (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm
  | cr => exact absurd rfl hne

/-- Universal `QueryCodeClampOKOn` + `QueryCodeCanonOn` for `mkSessQueryCodeAll_opCap`. -/
theorem mkSessQueryCodeAll_opCap_canonClamp {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcap : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : (g' : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag) →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote}
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hA₀prim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A₀ g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hClampPrim : ∀ g x y, isNonChalTag g → clampFn g x y = y)
    (chalQC : QueryCode I)
    (hChalClamp : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec; letI := BR.pairCodec
      PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x))
    (hChalCanon : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec; letI := BR.pairCodec
      ∀ P Q qBufOK,
        (∀ x, Q (.inr (.inr g₀)) x →
          qBufOK (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
        PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
          P Q qBufOK w (aEnc ℓ Pt) A (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
          (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
          (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A B (fun _ => True)
      (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)) ∧
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) A B (fun _ => True)
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have mkTag (g : J_re.Tag) (op : SessOp)
      (hOp : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = some op)
      (hNC : isNonChalTag g)
      (hadm : adm ℓ Pt (J_re.cod g) = true)
      (hno : layNoNatTag (sLay ℓ Pt (J_re.cod g) (adm_noTbl _ hadm)) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_re.dom g) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (BR.toQ g x))
      (hlay : ∀ x y, primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := W) (BR.toQ g x) (BR.ansFwd g x y) =
        layEnc (aEnc ℓ Pt) (sLay ℓ Pt (J_re.cod g) (adm_noTbl _ hadm)) y) :
      let Lx := fun x => (BitCodec.encode (BR.toQ g x)).length + capOp op
      let cod := J_re.cod g
      let c := codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capOp op))
        (sLayPtDesCode w hw0 cod (adm_noTbl _ hadm)) (5 + S0.len + 5) 5
      let l := 5 + S0.len + 5 + 5 + sLayPtDesLen w hw0 cod (adm_noTbl _ hadm) + 12
      let X := fun x => B * J_re.qCost g +
        (2 * (5 + S0.time x + 5) + Lx x + 4 + ndesTD (sLayPt ℓ Pt cod (adm_noTbl _ hadm)) w (capOp op) + 12)
      PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A c l 1 (fun _ => Comp.query (I := J_re) g (.var .zero)) X ∧
      ∀ P Q qBufOK,
        (∀ x, Q g x → qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
        PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
          P Q qBufOK w (aEnc ℓ Pt) A c l 1 (fun _ => Comp.query (I := J_re) g (.var .zero)) X := by
    have hb := sessTag_primCanonClamp_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (A := A) (A₀ := A₀) (clampFn := clampFn)
      hw0 (hcap op) hPt hLawful hSplitW hI g
      (fun x y => hAprim _ x y op hOp) (fun x y => hA₀prim _ x y op hOp)
      (fun x y => hClampPrim _ x y hNC) hadm hno S0 hbits hlay
    exact ⟨hb.1.mono_time (fun _ => Nat.le_add_left _ (B * J_re.qCost g)),
      fun P Q qB hB => primCanonC_mono_time (hb.2 P Q qB hB) (fun _ => Nat.le_add_left _ (B * J_re.qCost g))⟩
  have hBothTag : ∀ (g : J_re.Tag),
      PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A
        ((reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).gQ g)
        ((reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).lQ g)
        ((reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).rQ g)
        (fun _ => Comp.query (I := J_re) g (.var .zero))
        (fun x => B * J_re.qCost g +
          (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).XQ g x) ∧
      ∀ P Q qBufOK,
        (∀ x, Q g x →
          qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
        PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
          P Q qBufOK w (aEnc ℓ Pt) A
          ((reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).gQ g)
          ((reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).lQ g)
          ((reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).rQ g)
          (fun _ => Comp.query (I := J_re) g (.var .zero))
          (fun x => B * J_re.qCost g +
            (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).XQ g x) := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀))
    · exact nomatch h
    · exact mkTag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) .ptEnc rfl trivial rfl rfl
        (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (fun _ y => (sLay_layEnc PK _ y).symm)
    · exact mkTag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩) (.sym o) rfl trivial (symCod_adm o) (by cases o <;> rfl)
        (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (fun _ y => (symCod_layEnc o _ y).symm)
    · exact mkTag (.inl ⟨.inl (.inl (.inr o)), h⟩) (.grp o) rfl trivial (grpCod_adm o) (by cases o <;> rfl)
        (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
        (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (fun _ y => (grpCod_layEnc o _ y).symm)
    · exact mkTag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) .ptDec rfl trivial rfl rfl
        (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm)
    · cases o with
      | decEncCheck =>
        exact mkTag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) (.curve .decEncCheck) rfl trivial rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck) (fun _ y => (sLay_layEnc .bool _ y).symm)
      | checkRatchetKeyOnCurve =>
        exact mkTag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) (.curve .checkRatchetKeyOnCurve) rfl trivial rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve) (fun _ y => (sLay_layEnc .bool _ y).symm)
    · by_cases ho : spqrOpFlat o = true
      · dsimp only [reSampQC, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll,
          sessOpOfBaseTag]; simp only [ho, ↓reduceDIte]
        exact mkTag (.inl ⟨.inr o, h⟩) (.spqr o) rfl trivial (spqrCod_adm o) (by cases o <;> rfl)
          (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
          (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho) (fun _ y => (spqrCod_layEnc o _ y).symm)
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'
        exact mkTag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) (.spqr .spqrChainAddEpoch) rfl trivial
          (spqrCod_adm .spqrChainAddEpoch) rfl
          (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm)
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact mkTag (.inr (.inl ⟨.base .pt, h⟩)) .samplePt rfl trivial rfl rfl
          (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
          (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
          (fun _ y => (sLay_layEnc PtT _ y).symm)
    · exact ⟨hChalClamp g₀, hChalCanon g₀⟩
  exact ⟨fun g _ => (hBothTag g).1,
    fun P Q qBufOK hBuf g _ => (hBothTag g).2 P Q qBufOK (hBuf g)⟩

/-- Universal `QueryCodeClampOKOn` + `QueryCodeCanonOn` for `mkSessQueryCodeOfChal_opCap`. -/
theorem mkSessQueryCodeOfChal_opCap_canonClamp {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcap : ∀ o, Fits w (capOp o))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    (hLawful : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {A A₀ : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {clampFn : (g' : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag) →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).dom g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote →
      ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).cod g').denote}
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hA₀prim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A₀ g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (hClampPrim : ∀ g x y, isNonChalTag g → clampFn g x y = y)
    (chalQC : QueryCode I)
    (hChalClamp : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec; letI := BR.pairCodec
      PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clampFn w (aEnc ℓ Pt) A (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x))
    (hChalCanon : ∀ g₀ : I.Tag,
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      letI := BR.domCodec; letI := BR.pairCodec
      ∀ P Q qBufOK,
        (∀ x, Q (.inr (.inr g₀)) x →
          qBufOK (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
        PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
          P Q qBufOK w (aEnc ℓ Pt) A (chalQC.gQ g₀) (chalQC.lQ g₀) (chalQC.rQ g₀)
          (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
          (fun x => B * J_re.qCost (.inr (.inr g₀)) + chalQC.XQ g₀ x)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      A₀ clampFn w (aEnc ℓ Pt) A B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) ∧
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) A B
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I) g = true)
        (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hAll := mkSessQueryCodeAll_opCap_canonClamp (B := B) (A := A) (A₀ := A₀) (clampFn := clampFn)
    hw0 hcap hPt hLawful hSplitW hI hAprim hA₀prim hClampPrim chalQC hChalClamp hChalCanon
  have hEqQC : ∀ g : J_re.Tag, sessFlatTag g = true →
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).gQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).gQ g ∧
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).lQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).lQ g ∧
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).rQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).rQ g ∧
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)).XQ g =
        (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)).XQ g := by
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hU
    · exact nomatch h
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · have ho : spqrOpFlat o = true := hU
      dsimp only [reSampQC, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
        mkSessQueryCodeOfChal, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap, mkSessQueryCodeAll,
        sessOpOfBaseTag]
      simp only [ho, ↓reduceDIte]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨fun g hU => ?_, fun P Q qBufOK hBuf g hU => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hEqQC g hU
    rw [h1, h2, h3, h4]; exact hAll.1 g trivial
  · obtain ⟨h1, h2, h3, h4⟩ := hEqQC g hU
    rw [h1, h2, h3, h4]; exact hAll.2 P Q qBufOK hBuf g trivial

/-- **1. `ckaSessQueryCode_opCap` `QueryCodeCanonOn`.** -/
theorem ckaSessQueryCode_opCap_canonOn {ℓ w capChal B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (ckaChalAnsA_opCap capOp capChal) B
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) g = true)
        (reSampQC f (ckaSessQueryCode_opCap w hw0 capOp capChal)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hChal := fun g₀ : (ckaTargetIface ℓ Pt).Tag =>
    sessTag_primCanonClamp_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (A := ckaChalAnsA_opCap capOp capChal) (A₀ := ckaChalAnsA_opCap capOp capChal)
      (clampFn := fun _ _ y => y)
      hw0 hcapChal hPt (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split (ckaWireBij ℓ Pt)
      (.inr (.inr g₀)) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (ckaCod_adm g₀) (by cases g₀ <;> rfl)
      (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fun _ y => by
        rcases g₀ with _ | _ | _ | _ | _
        · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .send) _ y).symm
        · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .sendBad) _ y).symm
        · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .chall) _ y).symm
        · exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .receive) _ y).symm
        · exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV
            (sLay_ckaSt_layEnc _) y).symm)
  exact (mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := ckaChalAnsA_opCap capOp capChal) (A₀ := ckaChalAnsA_opCap capOp capChal)
    (clampFn := fun _ _ y => y)
    hw0 hcapOp hPt (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split (ckaWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (ckaWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (ckaWireBij ℓ Pt) capOp _)
    (fun _ _ _ _ => rfl) _
    (fun g₀ => (hChal g₀).1.mono_time (fun _ => Nat.le_add_left _ _))
    (fun g₀ P Q qB hB =>
      primCanonC_mono_time ((hChal g₀).2 P Q qB hB) (fun _ => Nat.le_add_left _ _))).2

/-- **2. `prngSessQueryCode_opCap` `QueryCodeCanonOn`.** -/
theorem prngSessQueryCode_opCap_canonOn {ℓ w capChal B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (prngChalAnsA_opCap capOp capChal) B
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) g = true)
        (reSampQC f (prngSessQueryCode_opCap w hw0 capOp capChal)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hChal := fun g₀ : (prngTargetIface ℓ Pt).Tag =>
    sessTag_primCanonClamp_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (A := prngChalAnsA_opCap capOp capChal) (A₀ := prngChalAnsA_opCap capOp capChal)
      (clampFn := fun _ _ y => y)
      hw0 hcapChal hPt (prng_primAdd_domain ℓ Pt hLawfulPt) prngG_sigma_split (prngWireBij ℓ Pt)
      (.inr (.inr g₀)) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (prngCod_adm g₀) (by cases g₀ <;> rfl)
      (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fun _ y => by
        rcases g₀ with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
        all_goals exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm)
  exact (mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := prngChalAnsA_opCap capOp capChal) (A₀ := prngChalAnsA_opCap capOp capChal)
    (clampFn := fun _ _ y => y)
    hw0 hcapOp hPt (prng_primAdd_domain ℓ Pt hLawfulPt) prngG_sigma_split (prngWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (prngWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (prngWireBij ℓ Pt) capOp _)
    (fun _ _ _ _ => rfl) _
    (fun g₀ => (hChal g₀).1.mono_time (fun _ => Nat.le_add_left _ _))
    (fun g₀ P Q qB hB =>
      primCanonC_mono_time ((hChal g₀).2 P Q qB hB) (fun _ => Nat.le_add_left _ _))).2

/-- **3. `fsSessQueryCode_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem fsSessQueryCode_opCap_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fsAnsA₀_opCap capOp capTag) (fsClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fsChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_opCap w hw0 capOp capTag capNat)) ∧
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (fsChalAnsA_opCap w capOp capTag capNat) B
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
        (reSampQC f (fsSessQueryCode_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  have hChal := fun g₀ : FSAEADTag =>
    sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (A := fsChalAnsA_opCap w capOp capTag capNat) (A₀ := fsAnsA₀_opCap capOp capTag)
      (clampFn := fsClampFn hw0 capNat)
      hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
      (.inr (.inr g₀)) (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (fun _ _ => rfl)
      (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fsHdrAns_layEnc g₀)
  exact mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := fsChalAnsA_opCap w capOp capTag capNat) (A₀ := fsAnsA₀_opCap capOp capTag)
    (clampFn := fsClampFn hw0 capNat)
    hw0 hcapOp hPt hL fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (fsaeadHeaderWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fsaeadHeaderWireBij ℓ Pt) capOp _)
    (fsClampFn_eq_on_nonChal hw0) (fsChalQC_tight w hw0 capTag capNat)
    (fun g₀ => (hChal g₀).1.mono_time (fun _ => Nat.le_add_left _ _))
    (fun g₀ P Q qB hB =>
      primCanonC_mono_time ((hChal g₀).2 P Q qB hB) (fun _ => Nat.le_add_left _ _))

private theorem f8ChalQC_tight35_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    {capTag : SMTag → ℕ} (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₀ : SMTag) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let qc := f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fig8AnsA₀_opCap capOp capTag) (fig8ClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) ∧
    ∀ P Q qBufOK,
      (∀ x, Q (.inr (.inr g₀)) x →
        qBufOK (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
      PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat)
        (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro f J_re BR qc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  by_cases hcr : g₀ = .cr
  · subst hcr
    exact f8ChalQC_cr_canonClamp (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capOp := capOp) (capTag := capTag)
      hw0 (hcapTag .cr) hcapNat hLawfulPt hPt
      (fig8AnsA₀_opCap capOp capTag) (fun _ _ => Iff.rfl)
      (fig8ClampFn hw0 capNat) (fun _ _ => rfl)
  · have hb := sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
      (clampFn := fig8ClampFn hw0 capNat)
      hw0 (hcapTag g₀) hcapNat hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
      (.inr (.inr g₀)) (fig8Cod_adm_ne_cr g₀ hcr)
      (fun _ _ => by cases g₀ <;> first | exact absurd rfl hcr | exact Iff.rfl)
      (fun _ _ => Iff.rfl) (fun _ _ => by cases g₀ <;> first | exact absurd rfl hcr | rfl)
      (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fig8SmAns_layEnc_ne_cr g₀ hcr)
    cases g₀ with
    | cr => exact absurd rfl hcr
    | tr | ch | dl | ij =>
        exact ⟨hb.1.mono_time (fun _ => Nat.le_add_left _ _),
          fun P Q qB hB => primCanonC_mono_time (hb.2 P Q qB hB) (fun _ => Nat.le_add_left _ _)⟩

private theorem dfChalQC_tight_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    {capTag : SMTagDF → ℕ} (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (g₀ : SMTagDF) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let qc := dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimClampOKC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (dfAnsA₀_opCap capOp capTag) (dfClampFn hw0 capNat) w (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) ∧
    ∀ P Q qBufOK,
      (∀ x, Q (.inr (.inr g₀)) x →
        qBufOK (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨(.inr (.inr g₀) : J_re.Tag), x⟩ : (wireSpec J_re).Domain))) →
      PrimCanonC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat)
        (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
        (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
        (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro f J_re BR qc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  by_cases hcr : g₀ = .cr
  · subst hcr
    exact dfChalQC_cr_canonClamp (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capOp := capOp) (capTag := capTag)
      hw0 (hcapTag .cr) hcapNat hLawfulPt hPt
      (dfAnsA₀_opCap capOp capTag) (fun _ _ => Iff.rfl)
      (dfClampFn hw0 capNat) (fun _ _ => rfl)
  · have hb := sessTag_primCanonClamp_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
      (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
      (clampFn := dfClampFn hw0 capNat)
      hw0 (hcapTag g₀) hcapNat hPt hL fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
      (.inr (.inr g₀)) (fig8DFCod_adm_ne_cr g₀ hcr)
      (fun _ _ => by cases g₀ <;> first | exact absurd rfl hcr | exact Iff.rfl)
      (fun _ _ => Iff.rfl) (fun _ _ => by cases g₀ <;> first | exact absurd rfl hcr | rfl)
      (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fig8SmDFAns_layEnc_ne_cr g₀ hcr)
    cases g₀ with
    | cr => exact absurd rfl hcr
    | tr | ch | dl | ij | df =>
        exact ⟨hb.1.mono_time (fun _ => Nat.le_add_left _ _),
          fun P Q qB hB => primCanonC_mono_time (hb.2 P Q qB hB) (fun _ => Nat.le_add_left _ _)⟩

/-- **4. `f8SessQueryCode_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem f8SessQueryCode_opCap_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    {capTag : SMTag → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fig8AnsA₀_opCap capOp capTag) (fig8ClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_opCap w hw0 capOp capTag capNat)) ∧
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) B
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
        (reSampQC f (f8SessQueryCode_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
    (clampFn := fig8ClampFn hw0 capNat)
    hw0 hcapOp hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    (fig8ClampFn_eq_on_nonChal hw0) (f8ChalQC_tight35 w hw0 capTag capNat)
    (fun g₀ => (f8ChalQC_tight35_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).1)
    (fun g₀ => (f8ChalQC_tight35_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).2)

/-- **5. `dfSessQueryCode_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem dfSessQueryCode_opCap_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    {capTag : SMTagDF → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (dfAnsA₀_opCap capOp capTag) (dfClampFn hw0 capNat) w (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = true)
      (reSampQC f (dfSessQueryCode_opCap w hw0 capOp capTag capNat)) ∧
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) B
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = true)
        (reSampQC f (dfSessQueryCode_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_opCap_canonClamp (B := B)
    (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
    (clampFn := dfClampFn hw0 capNat)
    hw0 hcapOp hPt hL fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    (dfClampFn_eq_on_nonChal hw0) (dfChalQC_tight w hw0 capTag capNat)
    (fun g₀ => (dfChalQC_tight_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).1)
    (fun g₀ => (dfChalQC_tight_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).2)

/-- **6. `f8SessQueryCodeAll_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem f8SessQueryCodeAll_opCap_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    {capTag : SMTag → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (fig8AnsA₀_opCap capOp capTag) (fig8ClampFn hw0 capNat) w (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat)) ∧
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
        (reSampQC f (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeAll_opCap_canonClamp (B := B)
    (A := fig8ChalAnsA_opCap w capOp capTag capNat) (A₀ := fig8AnsA₀_opCap capOp capTag)
    (clampFn := fig8ClampFn hw0 capNat)
    hw0 hcapOp hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _)
    (fig8ClampFn_eq_on_nonChal hw0) (f8ChalQC_tight35 w hw0 capTag capNat)
    (fun g₀ => (f8ChalQC_tight35_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).1)
    (fun g₀ => (f8ChalQC_tight35_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).2)

/-- **7. `dfSessQueryCodeAll_opCap` `QueryCodeClampOKOn` + `QueryCodeCanonOn`.** -/
theorem dfSessQueryCodeAll_opCap_canonClamp {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    {capTag : SMTagDF → ℕ} (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o))
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      (dfAnsA₀_opCap capOp capTag) (dfClampFn hw0 capNat) w (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat)) ∧
    ∀ P Q qBufOK,
      (∀ (g : J_re.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        P Q qBufOK w (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
        (reSampQC f (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat)) := by
  intro f J_re BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
    lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeAll_opCap_canonClamp (B := B)
    (A := dfChalAnsA_opCap w capOp capTag capNat) (A₀ := dfAnsA₀_opCap capOp capTag)
    (clampFn := dfClampFn hw0 capNat)
    hw0 hcapOp hPt hL fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
    (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _)
    (dfClampFn_eq_on_nonChal hw0) (dfChalQC_tight w hw0 capTag capNat)
    (fun g₀ => (dfChalQC_tight_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).1)
    (fun g₀ => (dfChalQC_tight_canonClamp (B := B) hw0 hcapTag hcapNat hLawfulPt hPt g₀).2)

/-- **8. `sessBasePtPrfQueryCodeTight` `QueryCodeCanonOn`.** -/
theorem sessBasePtPrfQueryCodeTight_canonOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let J_rs := reSampI (LiftCompileSessPt.sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    ∀ P Q qBufOK,
      (∀ (g : J_rs.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        P Q qBufOK w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
        (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  intro J_rs P Q qBufOK hBuf
  have hDomLaw := ptPrf_primAdd_domain ℓ Pt hLaw
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨g, x⟩ []
  have hsplit := sessBasePtPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  let Bw := LiftCompileSessPt.sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g)
        (adm_noTbl (J_rs.cod g) (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)),
      _ := fun g hno S0 hbits =>
    primCanonC_mono_time
      (nativeQueryPrimCanonNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := J_rs) (P := P) (Q := Q) (qBufOK := qBufOK)
        hw0 (sessBasePtPrfCapTight ℓ) g (fits_mono (sessBasePtPrfCapTight_le ℓ g) hcap) hPt
        (sessBasePtPrf_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hbits (hdec g) hsplit (hBuf g))
      (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [reSampQC, sessBasePtPrfQueryCodeTight]; simp only [ho, ↓reduceDIte]
      exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      dsimp only [reSampQC, sessBasePtPrfQueryCodeTight]
      simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
  · exact htag (.inr (.inr ())) rfl
      (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
      (extractPtPrfChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13)

/-- **9. `sessCoinBaseQueryCodeTight` `QueryCodeCanonOn`.** -/
theorem sessCoinBaseQueryCodeTight_canonOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w Bmul : ℕ} (hw0 : 0 < w) (hcap : Fits w (64 * ℓ + 2 ^ 26)) :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
    ∀ P Q qBufOK,
      (∀ (g : J_rs.Tag) x, Q g x →
        qBufOK (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        P Q qBufOK w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) Bmul (fun _ => True)
        (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) := by
  intro f BR
  let _ := BR.domCodec
  let _ := BR.pairCodec
  intro J_rs P Q qBufOK hBuf
  have hDomLaw := lawful_sessPrimQuery ℓ Pt hLaw
  have hdec : ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      BitCodec.decode (α := Σ g' : J_rs.Tag, (J_rs.dom g').denote)
        (BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)) =
      some (⟨g, x⟩, []) :=
    fun g x => by simpa using lawful_wireBij_domCodec BR hDomLaw ⟨g, x⟩ []
  have hsplit := sessCoinBase_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0
  let Bw := sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam
  have htag : ∀ (g : J_rs.Tag)
      (hno : layNoNatTag (sLayPt ℓ Pt (J_rs.cod g)
        (adm_noTbl (J_rs.cod g) (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam g))) = true)
      (S0 : NSerI w (aEnc ℓ Pt) regQ (J_rs.dom g) [])
      (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : J_rs.Tag, (J_rs.dom g').denote)),
      _ := fun g hno S0 hbits =>
    primCanonC_mono_time
      (nativeQueryPrimCanonNPt_cap (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := J_rs) (P := P) (Q := Q) (qBufOK := qBufOK)
        hw0 (sessCoinBaseCapTight ℓ) g (fits_mono (sessCoinBaseCapTight_le ℓ g) hcap) hPt
        (sessCoinBase_adm ℓ Pt C K Dh encPt encT decT lam) hno S0 hbits (hdec g) hsplit (hBuf g))
      (fun _ => Nat.le_add_left _ (Bmul * J_rs.qCost g))
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)) _
  · exact nomatch h
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩) rfl
      (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inl (.inr o)), h⟩)
      ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o)
  · exact htag (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩) rfl
      (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · exact htag (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .decEncCheck)
  · exact htag (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩) rfl
      (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve)
      (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] .checkRatchetKeyOnCurve)
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [reSampQC, sessCoinBaseQueryCodeTight]; simp only [ho, ↓reduceDIte]
      exact htag (.inl ⟨.inr o, h⟩) ((layNoNatTag_sLayPt _ _).trans (by cases o <;> rfl))
        (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] o ho)
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      dsimp only [reSampQC, sessCoinBaseQueryCodeTight]
      simp only [hf, Bool.false_eq_true, ↓reduceDIte]
      exact htag (.inl ⟨.inr .spqrChainAddEpoch, h⟩) rfl
        (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact htag (.inr (.inl ⟨.base .pt, hs⟩)) rfl
        (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [] ())
  · exact nomatch g₀

/-- **10. `spkPureRestQueryCode` `QueryCodeCanonOn`.** -/
theorem spkPureRestQueryCode_canonOn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w cap B : ℕ} (hw0 : 0 < w) (hcap : Fits w cap) :
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec
    letI := wb.pairCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
    let qc0 := spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap
    ∀ P Q qBufOK,
      (∀ x, Q (.inl (.inr (.inr ()))) x →
        qBufOK (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)).length
          (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        P Q qBufOK w (aEnc ℓ Pt)
        (fun g' _ y =>
          (layEnc (aEnc ℓ Pt)
            (sLayPt ℓ Pt (J_rs.cod g')
              (adm_noTbl (J_rs.cod g') (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0 g')))
            y).length ≤ cap)
        B (fun g => g = .inl (.inr (.inr ())))
        ({ gQ := qc0.gQ, lQ := qc0.lQ, rQ := qc0.rQ, XQ := qc0.XQ } : QueryCode J_rs) := by
  intro wb
  let _ := wb.domCodec
  let _ := wb.pairCodec
  intro J_rs qc0 P Q qBufOK hBuf g hg
  subst hg
  have hDomLaw := lawful_wireBij_domCodec wb (ptPrf_primAdd_domain ℓ Pt hLaw)
  have hPrim := nativeQueryPrimCanonNPt
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
    (P := P) (Q := Q) (qBufOK := qBufOK)
    hw0 hcap hPt (sessRest_ptPrf_adm ℓ Pt C K Dh encPt encT decT lam w hw0)
    (.inl (.inr (.inr ()))) rfl
    (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
    (fun x => extractPtPrfChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] x)
    (fun x => by
      have h := hDomLaw ⟨.inl (.inr (.inr ())), x⟩ []
      rwa [List.append_nil] at h)
    (sessRest_ptPrf_pair_split ℓ Pt C K Dh encPt encT decT lam w hw0)
    hBuf
  exact primCanonC_mono_time hPrim (fun _ => Nat.le_add_left _ _)

end QueryCodes

/-! ## §4. `stageQBufOK`, `coinQBufOK`, & `advQuerySitesAux_length_le` Bridges -/

section QBufBridges

/-- Challenger query-length predicate on `sessBaseIface` (`≤ n_out` on `.inr (.inr g₀)`, `True` on
primitive/sampler tags). -/
@[expose] def sessChalQDom {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ) :
    ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop
  | .inr (.inr g₀), x => (BitCodec.encode (hI.toQ g₀ x)).length ≤ n_out
  | _, _ => True

private theorem stageQBufOK_of_sumEncode {ιP ιG : Type} (Prim : OracleSpec ιP)
    (G_out : OracleSpec ιG) [BitCodec Prim.Domain] [BitCodec G_out.Domain] (n_out : ℕ) :
    ∀ (q : (Prim + G_out).Domain),
      (match q with | .inl _ => True | .inr gq => (BitCodec.encode gq).length ≤ n_out) →
      stageQBufOK Prim G_out n_out
        (BitCodec.encode (α := (Prim + G_out).Domain) q).length
        (BitCodec.encode (α := (Prim + G_out).Domain) q)
  | .inl pq, _ => ⟨pq, rfl⟩
  | .inr gq, h => ⟨Nat.succ_le_succ h, gq, rfl⟩

/-- Every `sessBaseIface` query satisfying `sessChalQDom hI n_out` produces a canonical
`stageQBufOK (sessPrimSpec ℓ Pt) W n_out` buffer. -/
theorem stageQBufOK_of_sessChalQDom {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    ∀ (g : J_re.Tag) (x : (J_re.dom g).denote),
      sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI n_out g x →
      stageQBufOK (sessPrimSpec ℓ Pt) W n_out
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_re).Domain)) := by
  intro f J_re BR g x hQ
  refine stageQBufOK_of_sumEncode (sessPrimSpec ℓ Pt) W n_out (BR.toQ g x) ?_
  rcases g with ⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, ho⟩ | (⟨s, hs⟩ | g₀)
  · exact nomatch ho
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · trivial
  · exact hQ

/-- Every `LiftCompileSessPt.sessBaseIface` (`extractPtPrfBaseIface`) query produces a canonical
`stageQBufOK (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out` buffer when `ptBitsOf Pt ≤ n_out`. -/
theorem stageQBufOK_of_sessBasePtPrf {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (hn : ptBitsOf Pt ≤ n_out)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let J_rs := reSampI (LiftCompileSessPt.sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) f
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      stageQBufOK (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length
        (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)) := by
  intro f J_rs BR g x
  refine stageQBufOK_of_sumEncode (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out (BR.toQ g x) ?_
  rcases g with ⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, ho⟩ | (⟨s, hs⟩ | ⟨⟩)
  · exact nomatch ho
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · exact nomatch hs
    · trivial
  · exact (hPt x).le.trans hn

/-- `stageQBufOK` on `sessRestReSampWireBij` (`spkLeakRedU`, `.inl (.inr (.inr ()))` query `x : Pt`). -/
theorem stageQBufOK_of_spkPureRest {ℓ w n_out : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hn : ptBitsOf Pt ≤ n_out)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let wb := sessRestReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := wb.domCodec
    let J_rs := reSampI (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (withBaseSmp (extractPtPrfBaseIface ℓ Pt)))
      (sessRestReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0)
    ∀ x : (J_rs.dom (.inl (.inr (.inr ())))).denote,
      stageQBufOK (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out
        (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)).length
        (BitCodec.encode (⟨(.inl (.inr (.inr ())) : J_rs.Tag), x⟩ : (wireSpec J_rs).Domain)) := by
  intro wb J_rs x
  exact stageQBufOK_of_sumEncode (sessPrimSpec ℓ Pt) (PtPrfG Pt) n_out
    (.inr (x : Pt)) ((hPt x).le.trans hn)

/-- Every `sessCoinBaseIface` query produces a canonical `SessCoin1Spec` query buffer
(`∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length`). -/
theorem coinQBufOK_of_sessCoinBase {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
    ∀ (g : J_rs.Tag) (x : (J_rs.dom g).denote),
      ∃ pq : (sessPrimSpec ℓ Pt).Domain,
        BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain) = BitCodec.encode pq ∧
          (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length =
            (BitCodec.encode (⟨g, x⟩ : (wireSpec J_rs).Domain)).length := by
  intro f BR
  let _ := BR.domCodec
  intro J_rs g x
  exact ⟨BR.toQ g x, rfl, rfl⟩

/-- Public length bound `(advQuerySitesAux pc xs).length ≤ xs.length` for `SessAdv*Spec.hSites*`. -/
theorem advQuerySitesAux_length_le {r_A : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_A)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, instr :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases instr <;> (simp only [advQuerySitesAux, List.length_cons]; omega)

end QBufBridges

end Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
