/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFChalAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp  -- proof-setup: allow-public-import shared sibling definitions and theorems
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.Queries
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI

/-!
# SessionTouchedSlices34QueryCodes — Slices s3 and s4 per-op QueryCodeOKOnHT and ExtOKCHaltOn

**Not trusted.** Split sub-module of `SessionTouchedSlices34` (`≤ 540s` per module).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWordWindow
  packBits)
open _root_.ReductionDsl (BV256 Comp Env Expr FSAEADTag Iface PlainT PtT SMTag SMTagDF Sig Ty
  atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface emptyOps fig8CtOfV fig8CtT fig8SmIface
  fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT
  fsaeadHeaderIface lctOfV lctT lpubOfV lpubT prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Compile.ExprCompile (ExtCode compileExpr exprExtra exprLen exprReq foldrX)
open Compile.ExtAssembleC (QueryCode)
open Compile.Interface (AnsPred ValFitsW exprFitsW regFp wireSpec)
open Compile.LoopBaseExt (loopBase)
open Compile.MacroWord.Nav (fits_mono)
open Compile.Phase (regX)
open Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Compile.QueryG (regQ)
open Compile.ReSamp (reSampI)
open Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Compile.Touched.ExprComp (asmExtOKCHaltOn)
open Compile.Touched.Native (NSerIT nwSer_serFOKT)
open Compile.Touched.Queries (ckaChalSer_t fig8SmChalSer_t
  fig8SmDFChalSer_t fsaeadHeaderChalSer_t lenGuardTagOK_HT prngChalSer_t)
open Compile.Touched.RunOrHalt (ExtOKCHaltOn PrimOKCHT QueryCodeOKOnHT)
open Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_domain lawful_primAdd_domain)
open Native.DesComb (layEnc_prod)
open Native.DesCost (ndesTD ndesTD_mono)
open Native.Layout (Lay layEnc layEncList)
open Native.PqLay (aEnc)
open Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length serKeepN_regFp_regQ)
open Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsRr_layEnc
  sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc sLay_smRr_layEnc)
open Native.SessLay (sLay sLay_layEnc)
open Native.SessLayPt (ptBitsOf sLayPt sLayPt_layEnc_eq_sLay)
open Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr
  encode_boolToParty fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr
  fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr lawful_wireBij_domCodec length_lt_layEncList
  prngChalSer prngChalSer_bits_inr regQ_ge13)
open Fig8ChallCodecs (clampCr clampCrRaw clampCr_eq_self clampNat
  clampNat_eq_self codeQueryNPost crPostExpr crPostExpr_exprExtra crPost_eval_of_len
  crPost_fitsW_of_len fig8CapNat fig8Cod_adm_ne_cr fig8CrRawT fig8CrRawT_adm
  fig8DFCod_adm_ne_cr fig8SmAns_layEnc_ne_cr fig8SmDFAns_layEnc_ne_cr fig8St_layEnc_toCrRaw
  fsHdrAns_layEnc natLeavesLt_clampNat natLeavesLt_ofCrRaw ofCrRaw_vR_gt_tcur
  sLayPtDesCodeCap sLayPtDesCodeCap_length sLayPtDesLenCap toCrRaw toCrRaw_clampCr_length_le
  valFitsW_clampNat valFitsW_ofCrRaw)
open Fig8Compile (cka_primAdd_domain prng_primAdd_domain
  reSampEC sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij)
open Fig8ExtCode (ckaG_sigma_split fig8DFG_sigma_split
  fig8G_sigma_split fsG_sigma_split pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits prngG_sigma_split
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessFlatTag sessWireAnsA
  sessWire_pair_split)
open Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd
  fig8DFToQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij
  prngWireBij)
open LinkSlices (NatLeavesLt)
open OuterDFChalAt (bPost)
open SessOpAnsCap (ckaChalAnsA_opCap ckaSessQueryCode_opCap
  dfChalAnsA_opCap dfSessQueryCodeAll_opCap dfSessQueryCode_opCap f8SessQueryCodeAll_opCap
  f8SessQueryCode_opCap fig8ChalAnsA_opCap fsChalAnsA_opCap fsSessQueryCode_opCap
  prngChalAnsA_opCap prngSessQueryCode_opCap sessAnsPred_opCap sessOpOfBaseTag)
open SessionTouchedClose (sessAtomicSampCodeR_ok35HT)
open SessionTouchedSlices34Clamp (
  mkSessQueryCodeAll_opCap_okOnHT mkSessQueryCodeOfChal_opCap_okOnHT queryPrimOKN_post_bPost_HT
  sLayPt_desFOKNT_clamp sessTag_primOKC_at_cap_HT sessTag_primOKC_capNat65_HT)

/-! ## §2a. Slice `s3` (`Fig8`) & §3a Slice `s4` (`OuterDF`) Closed `*_opCap` `ExtOKCHaltOn` -/

section Fig8AndOuterDFQueryCodes

section SharedRegimeBinders

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SBase(" W "," Ifc ")" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam Ifc
local notation "SRe(" W "," Ifc "," hw0 ")" =>
  reSampI (SBase(W, Ifc)) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam Ifc w hw0)
local notation "SBR(" W "," Ifc "," hw0 "," hI ")" =>
  sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam Ifc w hw0 hI
local notation "SFlat(" Ifc ")" => fun g =>
  sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (I := Ifc) g = true
local notation "SOpTag(" Ifc ")" => sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (I := Ifc)
local notation "SWA(" hI ")" => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) hI

private theorem sessAnsPred_opCap_prim_iff_local {ιW : Type} {W : OracleSpec ιW}
    [OracleRangeCodec W] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ) (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g : (SBase(W, I)).Tag) (x y) (o : SessOp) (ho : SOpTag(I) g = some o) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g x y ↔ SWA(hI) (capOp o) g x y := by
  rcases g with _ | (⟨_ | _ | (_ | _ | _ | _), h⟩ | _)
  · dsimp only [sessAnsPred_opCap]; rw [ho]
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · dsimp only [sessOpOfBaseTag] at ho; injection ho with hEq; subst hEq; rfl
  · cases ho

private theorem crTag_primOKCHT {cap capNat B : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (hcapCr : Fits w cap) (hcapNat : Fits w capNat)
    (hL : LawfulBitCodec (sessPrimSpec ℓ Pt + W).Domain)
    (hSplitW : ∀ (q : W.Domain) (a : W.Range q),
      BitCodec.encode (⟨q, a⟩ : Σ q : W.Domain, W.Range q) =
        BitCodec.encode q ++ (OracleRangeCodec.codec (G := W) q).encode a)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros)
    {A : AnsPred (SBase(W, I))}
    (P : ∀ q : (wireSpec (SRe(W, I, hw0))).Domain, (wireSpec _).Range q → Prop)
    (gCr : I.Tag)
    (toSt : (I.cod gCr).denote → (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote)
    (ofSt : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote → (I.cod gCr).denote)
    (hLeft : ∀ a, toSt (ofSt a) = a) (hRight : ∀ a, ofSt (toSt a) = a)
    (ePost : Expr (emptyOps (atomicSig ℓ Pt)) [fig8CrRawT] (I.cod gCr))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps (atomicSig ℓ Pt))) ePost (.cons v .nil) = 0)
    (hPostFit : ∀ (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
        (toCrRaw a)).length ≤ cap →
      exprFitsW w (aEnc ℓ Pt) ePost (.cons (clampCrRaw capNat a) .nil))
    (hPostEval : ∀ (a : (Ty.opt (fig8StT (ℓ := ℓ) (Pt := Pt))).denote),
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
        (toCrRaw a)).length ≤ cap →
      ePost.eval (.cons (clampCrRaw capNat a) .nil) = ofSt (clampCr capNat a))
    (hA_cr : ∀ (x : (I.dom gCr).denote) (a : (I.cod gCr).denote),
      A (.inr (.inr gCr)) x a ↔
        SWA(hI) cap (.inr (.inr gCr)) x a ∧
        ValFitsW w (aEnc ℓ Pt) (.opt fig8StT) (toSt a) ∧
        NatLeavesLt (capNat + 1) (.opt fig8StT) (toSt a) ∧
        ∀ yps, (toSt a).map fig8StOfV = some yps → ∀ k > yps.tcur, yps.vR k = none)
    (hPACr : ∀ x y, P ⟨.inr (.inr gCr), x⟩ y → SWA(hI) cap (.inr (.inr gCr)) x y)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom gCr) []) (hS0 : NSerIT S0)
    (hbits : ∀ x, S0.bits x = BitCodec.encode ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I
      hI).toQ (.inr (.inr gCr)) x))
    (hlay : ∀ (x : (I.dom gCr).denote) (a : (I.cod gCr).denote),
      primAddAnsBits
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inr gCr)) x)
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansFwd (.inr (.inr gCr)) x a) =
      layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT (adm_noTbl _ fig8CrRawT_adm))
        (toCrRaw (toSt a))) :
    let J_re := SRe(W, I, hw0)
    let B0 := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let BR := SBR(W, I, hw0, hI); letI := BR.domCodec; letI := BR.pairCodec
    let hntRaw := adm_noTbl (fig8CrRawT (ℓ := ℓ) (Pt := Pt)) fig8CrRawT_adm
    let E0 := loopBase (emptyOps (atomicSig ℓ Pt))
    PrimOKCHT (O := SOps) (I := J_re) P w M (aEnc ℓ Pt) A
      (codeQueryNPost (nwSerCode S0 regX) (pqLenGuardBlk cap)
        (sLayPtDesCodeCap w hw0 capNat fig8CrRawT hntRaw) (compileExpr w E0 ePost)
        (5 + S0.len + 5) 5 (sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw))
      (((5 + S0.len + 5) + 5 + sLayPtDesLenCap w hw0 capNat fig8CrRawT hntRaw + 12) +
        exprLen E0 ePost + 6)
      (max 3 (exprReq E0 ePost + 2))
      (d := J_re.dom (.inr (.inr gCr))) (u := J_re.cod (.inr (.inr gCr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr gCr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr gCr)) +
        (2 * (5 + S0.time x + 5) + ((BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length + cap) +
          4 + ndesTD (sLayPt ℓ Pt fig8CrRawT hntRaw) w
            ((BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length + cap) + 12 +
          bPost w * ePost.cost + 6)) := by
  intro J_re B0 BR hntRaw E0; let _ := BR.domCodec; let _ := BR.pairCodec
  have hdec : ∀ x : (J_re.dom (.inr (.inr gCr))).denote,
      BitCodec.decode (α := Σ g' : J_re.Tag, (J_re.dom g').denote)
        (BitCodec.encode (⟨(.inr (.inr gCr) : J_re.Tag), x⟩ :
          Σ g' : J_re.Tag, (J_re.dom g').denote)) =
      some (⟨(.inr (.inr gCr) : J_re.Tag), x⟩, []) :=
    fun x => by simpa using lawful_wireBij_domCodec BR hL ⟨(.inr (.inr gCr) : J_re.Tag), x⟩ []
  have hlenEq : ∀ (x : (I.dom gCr).denote) (a : (I.cod gCr).denote),
      SWA(hI) cap (.inr (.inr gCr)) x a ↔
        (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) (toCrRaw (toSt a))).length ≤ cap := by
    intro x a; change (primAddAnsBits (B0.toQ (.inr (.inr gCr)) x)
      (B0.ansFwd (.inr (.inr gCr)) x a)).length ≤ cap ↔ _
    rw [hlay x a]
  refine PrimOKCHT.mono_time ?_ (fun _ => Nat.le_add_left _ _)
  exact queryPrimOKN_post_bPost_HT (O := SOps) (I := J_re) P (A := A) (A₀ := SWA(hI) cap)
    (rawT := fig8CrRawT) (KeepS := SerKeepN regQ) (KeepD := (· = regFp))
    (OutS := fun n ws x => ws = packBits w (S0.bits x) ∧ n = (S0.bits x).length)
    (In := fun bs v => ∃ y, bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt fig8CrRawT hntRaw) y ∧
      Fits w bs.length ∧ v = clampNat capNat fig8CrRawT hntRaw y)
    hw0 (.inr (.inr gCr)) (fun _ a => clampCrRaw capNat (toSt a))
    (fun _ a => ofSt (clampCr capNat (toSt a))) ePost heZero
    (fun x a ha0 => valFitsW_clampNat hcapNat fig8CrRawT hntRaw (toCrRaw (toSt a))
      (Compile.Phase.fits_mono ((hlenEq x a).mp ha0) hcapCr))
    (fun x a ha0 => hPostFit (toSt a) ((hlenEq x a).mp ha0))
    (fun x a ha0 => hPostEval (toSt a) ((hlenEq x a).mp ha0))
    (fun x a hA => by
      obtain ⟨ha0, _, hnl, hcr⟩ := (hA_cr x a).mp hA
      exact ⟨ha0, by rw [clampCr_eq_self (toSt a) hnl hcr, hRight a]⟩)
    (fun x a ha0 => by
      have ha0' := (hlenEq x a).mp ha0
      refine (hA_cr x (ofSt (clampCr capNat (toSt a)))).mpr ⟨?_, ?_, ?_, ?_⟩
      · exact (hlenEq x _).mpr (by rw [hLeft]; exact le_trans (toCrRaw_clampCr_length_le (toSt a)) ha0')
      · rw [hLeft]; exact valFitsW_ofCrRaw (valFitsW_clampNat hcapNat fig8CrRawT hntRaw
          (toCrRaw (toSt a)) (Compile.Phase.fits_mono ha0' hcapCr))
      · rw [hLeft]; exact natLeavesLt_ofCrRaw (natLeavesLt_clampNat capNat fig8CrRawT hntRaw
          (toCrRaw (toSt a)))
      · rw [hLeft]; exact ofCrRaw_vR_gt_tcur (clampCrRaw capNat (toSt a)))
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length cap)
    (sLayPtDesCodeCap_length w hw0 capNat fig8CrRawT hntRaw) serKeepN_regFp_regQ rfl
    (fun p o hb hblk => nwSer_serFOKT hw0 regQ_ge13 S0 hS0 M p o hb regX hblk)
    (fun n ws x ⟨hws, hn⟩ => by
      change ws = packBits w (BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)) ∧
        n = (BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length
      rw [← hbits x]; exact ⟨hws, hn⟩)
    hdec
    (fun p o hblk =>
      ⟨pqLenGuardBlk_sessWireAnsA_ok (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) hw0 hcapCr hSplitW hI M p o hblk,
       lenGuardTagOK_HT (I := J_re) P
         (fun g' x' y' => (primAddAnsBits (B0.toQ g' x') (B0.ansFwd g' x' y')).length)
         (fun _ _ _ => Iff.rfl)
         (fun g' x' y' => by
           have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt)
             (encT := encT) (decT := decT) (lam := lam) hSplitW hI g' x' y'
           change (BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩).length =
             (BR.domCodec.encode ⟨g', x'⟩).length + _
           rw [show BR.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ = B0.pairCodec.encode ⟨⟨g', x'⟩, y'⟩ from rfl,
             show BR.domCodec.encode ⟨g', x'⟩ = B0.domCodec.encode ⟨g', x'⟩ from rfl,
             hsp, List.length_append])
         hcapCr hblk (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
         ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPACr⟩)
    (fun p o hb hblk =>
      sLayPt_desFOKNT_clamp hw0 hcapNat hPt fig8CrRawT fig8CrRawT_adm M p o hb hblk)
    (fun x a ha0 => by
      have hfit : Fits w (primAddAnsBits (B0.toQ (.inr (.inr gCr)) x)
          (B0.ansFwd (.inr (.inr gCr)) x a)).length := by
        rw [hlay x a]; exact Compile.Phase.fits_mono ((hlenEq x a).mp ha0) hcapCr
      exact ⟨primAddAnsBits (B0.toQ (.inr (.inr gCr)) x) (B0.ansFwd (.inr (.inr gCr)) x a),
        ⟨toCrRaw (toSt a), hlay x a, hfit, rfl⟩,
        sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hSplitW hI (.inr (.inr gCr)) x a⟩)
    (fun x a ha0 => by
      have hsp := sessWire_pair_split (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hSplitW hI (.inr (.inr gCr)) x a
      change (B0.pairCodec.encode ⟨⟨.inr (.inr gCr), x⟩, a⟩).length ≤
        (BitCodec.encode (B0.toQ (.inr (.inr gCr)) x)).length + cap
      rw [hsp, List.length_append]; exact Nat.add_le_add_left ha0 _)
    (fun _ _ _ => le_rfl) (ndesTD_mono (sLayPt ℓ Pt fig8CrRawT hntRaw) w)

private theorem sessBaseExtCodeC_extOKCHaltOn_of_qc (hw0 : 0 < w) (hw64 : 64 ≤ w)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (M : RAMMacros) (E : ExtCode SOps) (qc : QueryCode (SBase(W, I)))
    (U : (SRe(W, I, hw0)).Tag → Prop) (A : AnsPred (SRe(W, I, hw0)))
    (P : ∀ q : (wireSpec (SRe(W, I, hw0))).Domain, (wireSpec _).Range q → Prop)
    (hQC : let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let BR := SBR(W, I, hw0, hI); letI := BR.domCodec; letI := BR.pairCodec
      QueryCodeOKOnHT (O := SOps) P w M (aEnc ℓ Pt) A 35 U (reSampQC f qc)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let BR := SBR(W, I, hw0, hI); letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P U w M (aEnc ℓ Pt) A 35 E (reSampEC f (sessBaseExtCodeC w hw0 qc)) := by
  intro f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
  exact asmExtOKCHaltOn P U _ _ _ (by decide)
    (sessAtomicSampCodeR_ok35HT (hw0 := hw0) hw64 M P A rfl) hQC
    (concreteCompMapCfmCode_okHT P (by decide : 35 ≤ 35))

private theorem f8ChalQC35_opCap_primOKCHT {capNat B : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros)
    (P : ∀ q : (wireSpec (SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)
    (g₀ : SMTag) :
    let J_re := SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0)
    let BR := SBR(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0, fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let qc := SessOpAnsCap.f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimOKCHT (O := SOps) (I := J_re) P w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat)
      (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro J_re BR qc; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  by_cases hcr : g₀ = .cr
  · subst hcr
    exact crTag_primOKCHT (fig8SmWireBij ℓ Pt) hw0 (hcapTag .cr) hcapNat hL fig8G_sigma_split hPt
      M P .cr id id (fun _ => rfl) (fun _ => rfl) (crPostExpr (capTag .cr))
      (crPostExpr_exprExtra _) (fun _ h => crPost_fitsW_of_len hw0 (hcapTag .cr) h)
      (fun _ h => crPost_eval_of_len h) (fun _ _ => Iff.rfl) (hPAchal .cr)
      (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
      (fig8SmChalSer_t w regQ_ge13 [true] .cr)
      (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr) (fun _ a => fig8St_layEnc_toCrRaw a)
  · have hne (g : SMTag) (hg : g ≠ .cr)
        (hAg : ∀ x y, fig8ChalAnsA_opCap w capOp capTag capNat (.inr (.inr g)) x y ↔
          SWA(fig8SmWireBij ℓ Pt) (capTag g) (.inr (.inr g)) x y ∧
          ValFitsW w (aEnc ℓ Pt) ((SBase(Fig8G Pt ℓ, fig8SmIface ℓ Pt)).cod (.inr (.inr g))) y ∧
          NatLeavesLt (capNat + 1) ((SBase(Fig8G Pt ℓ, fig8SmIface ℓ Pt)).cod (.inr (.inr g))) y) :=
      sessTag_primOKC_capNat65_HT hw0 (hcapTag g) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr g)) P
        (fig8Cod_adm_ne_cr g hg) hAg (hPAchal g)
        (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g)
        (fig8SmChalSer_t w regQ_ge13 [true] g)
        (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g)
        (fig8SmAns_layEnc_ne_cr g hg)
    cases g₀ with
    | cr => exact absurd rfl hcr
    | tr | ch | dl | ij =>
        exact PrimOKCHT.mono_time (hne _ hcr (fun _ _ => Iff.rfl)) fun _ => by
          split_ifs with ht
          · exact Nat.le_add_left _ _
          · exact absurd rfl ht

private theorem dfChalQC35_opCap_primOKCHT {capNat B : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros)
    (P : ∀ q : (wireSpec (SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0))).Domain,
      (wireSpec _).Range q → Prop)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y)
    (g₀ : SMTagDF) :
    let J_re := SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0)
    let BR := SBR(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0, fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let qc := SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    PrimOKCHT (O := SOps) (I := J_re) P w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat)
      (qc.gQ g₀) (qc.lQ g₀) (qc.rQ g₀)
      (d := J_re.dom (.inr (.inr g₀))) (u := J_re.cod (.inr (.inr g₀)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr g₀)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr g₀)) + qc.XQ g₀ x) := by
  intro J_re BR qc; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
  by_cases hcr : g₀ = .cr
  · subst hcr
    exact crTag_primOKCHT (fig8SmDFWireBij ℓ Pt) hw0 (hcapTag .cr) hcapNat hL fig8DFG_sigma_split
      hPt M P .cr id id (fun _ => rfl) (fun _ => rfl) (crPostExpr (capTag .cr))
      (crPostExpr_exprExtra _) (fun _ h => crPost_fitsW_of_len hw0 (hcapTag .cr) h)
      (fun _ h => crPost_eval_of_len h) (fun _ _ => Iff.rfl) (hPAchal .cr)
      (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
      (fig8SmDFChalSer_t w regQ_ge13 [true] .cr)
      (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr)
      (fun _ a => fig8St_layEnc_toCrRaw a)
  · have hne (g : SMTagDF) (hg : g ≠ .cr)
        (hAg : ∀ x y, dfChalAnsA_opCap w capOp capTag capNat (.inr (.inr g)) x y ↔
          SWA(fig8SmDFWireBij ℓ Pt) (capTag g) (.inr (.inr g)) x y ∧
          ValFitsW w (aEnc ℓ Pt) ((SBase(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt)).cod (.inr (.inr g))) y ∧
          NatLeavesLt (capNat + 1) ((SBase(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt)).cod (.inr (.inr g))) y) :=
      sessTag_primOKC_capNat65_HT hw0 (hcapTag g) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr g)) P
        (fig8DFCod_adm_ne_cr g hg) hAg (hPAchal g)
        (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g)
        (fig8SmDFChalSer_t w regQ_ge13 [true] g)
        (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g)
        (fig8SmDFAns_layEnc_ne_cr g hg)
    cases g₀ with
    | cr => exact absurd rfl hcr
    | tr | ch | dl | ij | df =>
        exact PrimOKCHT.mono_time (hne _ hcr (fun _ _ => Iff.rfl)) fun _ => by
          split_ifs with ht
          · exact Nat.le_add_left _ _
          · exact absurd rfl ht

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `ckaSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem ckaSessExtCodeC_extOKCHaltOn_closed {capChal : ℕ} [Inhabited Pt] {capOp : SessOp → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(CkaG Pt, ckaTargetIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(ckaTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(ckaWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(ckaWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let BR := SBR(CkaG Pt, ckaTargetIface ℓ Pt, hw0, ckaWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(ckaTargetIface ℓ Pt)) w M (aEnc ℓ Pt)
      (ckaChalAnsA_opCap capOp capChal) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode_opCap w hw0 capOp capChal))) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  refine sessBaseExtCodeC_extOKCHaltOn_of_qc hw0 hWin.1 (ckaWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
      ckaG_sigma_split (ckaWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (ckaWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_)
  exact PrimOKCHT.mono_time (sessTag_primOKC_at_cap_HT hw0 hcapChal hPt
    (cka_primAdd_domain ℓ Pt hLawfulPt) ckaG_sigma_split (ckaWireBij ℓ Pt)
    (A := ckaChalAnsA_opCap capOp capChal) M (.inr (.inr g₀)) P (fun _ _ => Iff.rfl) (hPAchal g₀)
    (ckaCod_adm g₀) (by cases g₀ <;> rfl) (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (ckaChalSer_t w regQ_ge13 [true] g₀) (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
    (fun _ y => by cases g₀ with
      | send | sendBad | chall | receive => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm
      | corr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV
          (sLay_ckaSt_layEnc _) y).symm)) (fun _ => Nat.le_add_left _ _)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `prngSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem prngSessExtCodeC_extOKCHaltOn_closed {capChal : ℕ} {capOp : SessOp → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(PrngG Pt, prngTargetIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(prngTargetIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(prngWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(prngWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let BR := SBR(PrngG Pt, prngTargetIface ℓ Pt, hw0, prngWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(prngTargetIface ℓ Pt)) w M (aEnc ℓ Pt)
      (prngChalAnsA_opCap capOp capChal) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (prngSessQueryCode_opCap w hw0 capOp capChal))) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  refine sessBaseExtCodeC_extOKCHaltOn_of_qc hw0 hWin.1 (prngWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
      prngG_sigma_split (prngWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (prngWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_)
  exact PrimOKCHT.mono_time (sessTag_primOKC_at_cap_HT hw0 hcapChal hPt
    (prng_primAdd_domain ℓ Pt hLawfulPt) prngG_sigma_split (prngWireBij ℓ Pt)
    (A := prngChalAnsA_opCap capOp capChal) M (.inr (.inr g₀)) P (fun _ _ => Iff.rfl) (hPAchal g₀)
    (prngCod_adm g₀) (by cases g₀ <;> rfl) (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (prngChalSer_t w regQ_ge13 [true] g₀) (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
    (fun _ y => by cases g₀ <;> exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) _ _ y).symm))
    (fun _ => Nat.le_add_left _ _)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `fsSessQueryCode_opCap` (`s3` & `s4`).** -/
theorem fsSessExtCodeC_extOKCHaltOn_closed {capNat : ℕ} {capOp : SessOp → ℕ}
    {capTag : FSAEADTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fsaeadHeaderIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fsaeadHeaderWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fsaeadHeaderWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let BR := SBR(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt, hw0, fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(fsaeadHeaderIface ℓ Pt)) w M (aEnc ℓ Pt)
      (fsChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_opCap w hw0 capOp capTag capNat))) := by
  intro hw0 f BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
  refine sessBaseExtCodeC_extOKCHaltOn_of_qc hw0 hWin.1 (fsaeadHeaderWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT hw0 hcapOp hPt hL fsG_sigma_split
      (fsaeadHeaderWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (fsaeadHeaderWireBij ℓ Pt) capOp _) hPAprim _ M fun g₀ => ?_)
  exact PrimOKCHT.mono_time (sessTag_primOKC_capNat65_HT hw0 (hcapTag g₀) hcapNat hPt hL
    fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_opCap w capOp capTag capNat)
    M (.inr (.inr g₀)) P (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl) (hPAchal g₀)
    (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (fsaeadHeaderChalSer_t w regQ_ge13 [true] g₀)
    (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) (fsHdrAns_layEnc g₀))
    (fun _ => Nat.le_add_left _ _)

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `f8SessQueryCode_opCap` (`s3`).** -/
theorem f8SessExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let BR := SBR(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0, fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(fig8SmIface ℓ Pt)) w M (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (f8SessQueryCode_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
      fig8G_sigma_split (fig8SmWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _) hPAprim _ M
      (f8ChalQC35_opCap_primOKCHT (capOp := capOp) _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

/-- **Closed `ExtOKCHaltOn` (`B = 35`) for `dfSessQueryCode_opCap` (`s4`).** -/
theorem dfSessExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := SBR(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0, fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (SFlat(fig8SmIfaceDF ℓ Pt)) w M (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCode_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmDFWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeOfChal_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
      fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _) hPAprim _ M
      (dfChalQC35_opCap_primOKCHT _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

/-- **Closed all-tag `ExtOKCHaltOn` (`fun _ => True`, `B = 35`) for `f8SessQueryCodeAll_opCap`
(`s4` `simFig8`).** -/
theorem f8SessAllExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8G Pt ℓ, fig8SmIface ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIface ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let BR := SBR(Fig8G Pt ℓ, fig8SmIface ℓ Pt, hw0, fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0
        (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeAll_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
      fig8G_sigma_split (fig8SmWireBij ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmWireBij ℓ Pt) capOp _) hPAprim _ M
      (f8ChalQC35_opCap_primOKCHT (capOp := capOp) _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

/-- **Closed all-tag `ExtOKCHaltOn` (`fun _ => True`, `B = 35`) for `dfSessQueryCodeAll_opCap`
(`s4` `simDeliverForge`).** -/
theorem dfSessAllExtCodeC_extOKCHaltOn_closed {capNat : ℕ} [Inhabited Pt]
    {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hWin : RAMWordWindow w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) (E : ExtCode SOps)
    (P : ∀ q : (wireSpec (SRe(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt,
      Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1))).Domain, (wireSpec _).Range q → Prop)
    (hPAprim : ∀ g x y o, SOpTag(fig8SmIfaceDF ℓ Pt) g = some o →
      P ⟨g, x⟩ y → SWA(fig8SmDFWireBij ℓ Pt) (capOp o) g x y)
    (hPAchal : ∀ g₀ x y, P ⟨.inr (.inr g₀), x⟩ y →
      SWA(fig8SmDFWireBij ℓ Pt) (capTag g₀) (.inr (.inr g₀)) x y) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let BR := SBR(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, hw0, fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    ExtOKCHaltOn P (fun _ => True) w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) 35 E
      (reSampEC f (sessBaseExtCodeC w hw0
        (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat))) :=
  sessBaseExtCodeC_extOKCHaltOn_of_qc _ hWin.1 (fig8SmDFWireBij ℓ Pt) M E _ _ _ P
    (mkSessQueryCodeAll_opCap_okOnHT _ hcapOp hPt
      (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
      fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) P
      (sessAnsPred_opCap_prim_iff_local (fig8SmDFWireBij ℓ Pt) capOp _) hPAprim _ M
      (dfChalQC35_opCap_primOKCHT _ hcapTag hcapNat hLawfulPt hPt M P hPAchal))

end SharedRegimeBinders

end Fig8AndOuterDFQueryCodes

end Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
