/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import mkSessQueryCodeOfChal_cap, mkSessQueryCodeAll_cap, f8ChalQC_tight, and fsChalQC_tight appear in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import DFSimPkg, dfStepTD, dfStepTS, and sLayPtK appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SessAdvUnliftSimHoles and sessPrimDefault_ans_bits_le appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Per-`SessOp` Primitive Answer Caps (`sessOpAnsCap`) and Tight `QueryCode`s (`Session/SessOpAnsCap`, AR)

**Not trusted.** Implements the per-`SessOp` primitive answer bit-length cap
`sessOpAnsCap ℓ : SessOp → ℕ`, eliminating uniform `18 * ℓ + 2 ^ 23` charging on fixed-size
primitive ops (such as `50,002 × .hmacSha256Op` in `fsRecvExpr.skipFold1` and `60,000 × .chainStep`
in `advanceChainC`) across both `Fig8Slice` (C7) and `OuterDFSlice` (C8), with **zero changes to
any game `WF` or headline premise**:

1. **Per-`SessOp` answer cap (`sessOpAnsCap ℓ`) & `sessPrimImpl` / `default` bounds (`§1`)**:
   * `.sym (.aes256CbcEnc | .aes256CbcDec | .signalMsgEncode) ↦ 18 * ℓ + 2 ^ 14`
   * `.spqr .spqrChainNextKey ↦ 1024`; all other `.spqr _ ↦ 2 ^ 23`
   * All other 17 `SessOp`s (including `.hmacSha256Op`, `.chainStep`, `.deriveMsgKeys`,
     `.ptEncBytes`, `.ptDh`, `.samplePt`) `↦ 1024`.
   * `sessPrimImpl_ans_bits_le_opCap` and `sessPrimDefault_ans_bits_le_opCap`: every `sessPrimImpl`
     answer and every `default` fallback satisfies `|encode a| ≤ sessOpAnsCap ℓ o ≤ 18 * ℓ + 2 ^ 23`.
2. **Per-`SessOp` `AnsPred`s (`sessAnsPred_opCap`, `*_ChalAnsA_opCap`), `GsuppFiniteAll`, and
   `SessAdvUnliftSimHoles` bridges (`§2`)**:
   * `sessAdvSimHoles_of_redHolesRB_opCap` and `dfSimPkg_to_sessAdvSimHoles_opCap`.
3. **Threaded `mkSessQueryCodeOfChal_opCap` & `mkSessQueryCodeAll_opCap` (`§3–§4`)**:
   * Closed `QueryCodeOKOn`, `QueryW` / `QueryL` / `QueryR`, `RedGenOK1 35`, and per-`SessOp`
     `XQ + 6` bounds (`mkSessQueryCodeOfChal_opCap_prim_XQ_le`,
     `mkSessQueryCodeAll_opCap_prim_XQ_le`), plus ready-to-use `ckaSessQueryCode_opCap`,
     `prngSessQueryCode_opCap`, `fsSessQueryCode_opCap`, `f8ChalQC_tight35`,
     `f8SessQueryCode_opCap`, `dfChalQC_tight`, `dfSessQueryCode_opCap`,
     `f8SessQueryCodeAll_opCap`, and `dfSessQueryCodeAll_opCap`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey SignalMessage aesCbcEncrypt)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (sessPrimAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG SessPrimArgs advDflt advWire gameOf)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMMacros
  RAMSnapshot)
open ReductionDsl (CKATag Comp CostedReduction FSAEADTag GameCodec Iface PK PRNGTag PlainT PtT
  SMTag SMTagDF Ty atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT ckaTargetIface
  fig8CtOfV fig8CtT fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface lpubOfV lpubT
  prngTargetIface smRrDec smRrT)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod sessPrimImpl sessPrimSpec
  spqrChainNextKeyEval)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bool_len
  encode_bv8_list_len encode_option_len_le encode_option_none_len encode_option_some_len
  encode_plain_len encode_prod_len encode_sum_inl_len encode_sum_inr_len sessPrimImpl_shortAnsAt
  shortAnsAt_sessPrimSigma_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1 RedHolesRB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK fits_mono regX)
open Computational.Proofs.WordRAM.Compile.QueryG (PrimOKC.mono_time regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_ckaG_sigma
  lawful_fig8DFG_domain lawful_fig8G_domain lawful_fsG_domain lawful_fsG_sigma
  lawful_primAdd_domain lawful_prngG_sigma)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm fsaeadHeaderCod_adm
  grpCod_adm grpCod_layEnc prngCod_adm sLay_ckaSt_layEnc sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc
  sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc sLay_opt_map_layEnc
  sLay_smRr_layEnc spqrCod_adm spqrCod_layEnc symCod_adm symCod_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalSer ckaChalSer_bits_inr curveOpDomSer
  curveOpDomSer_bits fig8SmChalSer fig8SmChalSer_bits_inr fig8SmDFChalSer
  fig8SmDFChalSer_bits_inr fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr grpOpDomSer
  grpOpDomSer_bits prngChalSer prngChalSer_bits_inr ptDecDomSer ptDecDomSer_bits ptEncDomSer
  ptEncDomSer_bits regQ_ge13 samplePtDomSer samplePtDomSer_bits spqrFlatOpDomSer
  spqrFlatOpDomSer_bits spqrOpFlat symOpDomSer symOpDomSer_bits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
  mkSessQueryCodeOfChal_queryR)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fig8ChalAnsA_at
  fig8Cod_adm_ne_cr fig8DFCod_adm_ne_cr fsCapNat fsChalAnsA_at fsChalQC_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams cka_primAdd_domain
  fig8ToSessOps liftSessBaseRed prng_primAdd_domain reSampEC sessBaseIface sessBaseWireBij
  sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK ckaG_sigma_split
  fig8DFG_sigma_split fig8G_sigma_split fig8ToSessOps_redOps fig8UnliftedOpB fsG_sigma_split
  mkNativeChalQueryCode mkSessQueryCodeOfChal prngG_sigma_split reSampQC
  reSamp_liftFig8_queriesIn_flat sessBaseExtCodeC sessFlatTag sessPureExtCode
  sessRedGenOK1_of_queryCodeOKOn sessUnliftedOpB sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (clampQueryCode fig8SmDFCodecCode
  mkSessQueryCodeOfChal_queryW sessSmallTag)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (f8ChalQC_tight f8ChalQC_tight_ok
  fsChalQC_tight mkSessQueryCodeAll_cap mkSessQueryCodeOfChal_cap ndesTD65 primTagXQCap
  sessTag_primOKC_at_cap sessTag_primOKC_capNat_tight tyNoList)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8AnsFwd fig8DFAnsFwd fig8DFToQ
  fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsFwd fsHdrToQ fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at dfChalQC_at
  dfChalQC_at_cr_primOKC dfChalQC_at_rQ_le f8ChalQC_at f8ChalQC_at_cr_primOKC f8ChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg
  dfSimPkg_to_natCodecHolesRB dfStepTD dfStepTS mkSessQueryCodeOfChal_cap_prim_XQ_le)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKit (mkSessQueryCodeAll_queryR)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (df_gsuppFiniteAll_of_wire_cr)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (compQFit_true f8_gsuppFiniteAll_of_wire_cr
  sessPrimDefault_ans_bits_le)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

namespace Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-! ## §1. Per-`SessOp` Answer Cap (`sessOpAnsCap`) & `sessPrimImpl` / `default` Bounds -/

/-- Per-`SessOp` encoded answer bit-length ceiling:
* `.sym (.aes256CbcEnc | .aes256CbcDec | .signalMsgEncode)`: `18 * ℓ + 2 ^ 14`
* `.spqr .spqrChainNextKey`: `1024`
* All other `.spqr _`: `2 ^ 23`
* All other `SessOp`s (including `.hmacSha256Op` and `.chainStep`): `1024`. -/
@[expose] def sessOpAnsCap (ℓ : ℕ) : SessOp → ℕ
  | .sym .aes256CbcEnc | .sym .aes256CbcDec | .sym .signalMsgEncode => 18 * ℓ + 2 ^ 14
  | .spqr .spqrChainNextKey => 1024
  | .spqr _ => 2 ^ 23
  | _ => 1024

theorem sessOpAnsCap_ge_1024 (ℓ : ℕ) (o : SessOp) : 1024 ≤ sessOpAnsCap ℓ o := by
  rcases o with o | o | o | _ | _ | o | _ <;>
    first | (cases o <;> dsimp only [sessOpAnsCap] <;> omega) | (dsimp only [sessOpAnsCap]; omega)

theorem sessOpAnsCap_le_primCap (ℓ : ℕ) (o : SessOp) : sessOpAnsCap ℓ o ≤ 18 * ℓ + 2 ^ 23 := by
  rcases o with o | o | o | _ | _ | o | _ <;>
    first | (cases o <;> dsimp only [sessOpAnsCap] <;> omega) | (dsimp only [sessOpAnsCap]; omega)

theorem fits_sessOpAnsCap {ℓ w : ℕ} (h : Fits w (18 * ℓ + 2 ^ 23)) (o : SessOp) :
    Fits w (sessOpAnsCap ℓ o) :=
  fits_mono (sessOpAnsCap_le_primCap ℓ o) h

/-- Every `default` fallback value of `instBitCodecSessCod ℓ Pt o` encodes in `≤ sessOpAnsCap ℓ o`
bits when `Pt` encodes in `≤ 512` bits (via `SessLiftSOK.sessPrimDefault_ans_bits_le`). -/
theorem sessPrimDefault_ans_bits_le_opCap (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (o : SessOp) :
    ((instBitCodecSessCod ℓ Pt o).encode default).length ≤ sessOpAnsCap ℓ o :=
  (sessPrimDefault_ans_bits_le ℓ Pt hPt o).trans (sessOpAnsCap_ge_1024 ℓ o)

/-- **Per-`SessOp` bit-length bound on `sessPrimImpl` answers:** every answer `a` in the support of
`sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q` encodes in `≤ sessOpAnsCap ℓ q.1` bits. -/
theorem sessPrimImpl_ans_bits_le_opCap (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (q : SessPrimQuery ℓ Pt) (a : (sessPrimSpec ℓ Pt).Range q)
    (ha : a ∈ support (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam q)) :
    ((instBitCodecSessCod ℓ Pt q.1).encode a).length ≤ sessOpAnsCap ℓ q.1 := by
  have hshort := sessPrimImpl_shortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam q a ha
  rw [shortAnsAt_sessPrimSigma_iff] at hshort
  rcases q with ⟨o, x⟩
  rcases o with o | o | o | ⟨⟩ | ⟨⟩ | o | ⟨⟩
  · cases o with
    | sessionKeyPairGen =>
        change (BitCodec.encode a).length ≤ 1024; rw [encode_prod_len, pk_len, encode_bitvec_len]; decide
    | sessionRootCreateChain =>
        change (BitCodec.encode a).length ≤ 1024
        exact (encode_option_len_le a 512 fun _ _ => by rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]).trans (by decide)
    | chainStep =>
        change (BitCodec.encode a).length ≤ 1024
        exact (encode_option_len_le a 544 fun _ _ => by
          rw [encode_prod_len, encode_prod_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]).trans (by decide)
    | deriveMsgKeys =>
        change (BitCodec.encode a).length ≤ 1024
        rw [encode_prod_len, encode_prod_len, encode_prod_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len, encode_bitvec_len]; decide
    | aes256CbcEnc =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨k, iv, pt⟩ := x
        change (BitCodec.encode ((aesCbcEncrypt C.E k iv pt.toList).take (32 * (ℓ / 32 + 2)))).length ≤ 18 * ℓ + 2 ^ 14
        rw [encode_bv8_list_len]
        have := List.length_take_le (32 * (ℓ / 32 + 2)) (aesCbcEncrypt C.E k iv pt.toList)
        have := Nat.mul_div_le ℓ 32; omega
    | aes256CbcDec =>
        change (BitCodec.encode (a : Option (Plain ℓ))).length ≤ 18 * ℓ + 2 ^ 14
        exact (encode_option_len_le a (8 * ℓ) fun _ _ => by rw [encode_plain_len]).trans (by omega)
    | signalMsgEncode =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        obtain ⟨⟨msgVer, rk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩ := x
        change (BitCodec.encode ((SignalMessage.new C.F protoSignalCodec msgVer macKey addr? rk ctr
          prevCtr ct idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24)))).length ≤ 18 * ℓ + 2 ^ 14
        rw [encode_bv8_list_len]
        have := List.length_take_le (32 * (2 * (ℓ / 32) + 24))
          (SignalMessage.new C.F protoSignalCodec msgVer macKey addr? rk ctr prevCtr ct idS idR pqMsg).serialized
        have := Nat.mul_div_le ℓ 32; omega
    | signalMsgVerifyMac => change (BitCodec.encode a).length ≤ 1024; rw [encode_bool_len]; decide
    | hmacSha256Op _ | aes256EncBlock | aes256DecBlock => change (BitCodec.encode a).length ≤ 1024; rw [encode_bitvec_len]; decide
  · cases o with
    | ptBase | ptLam | ptDh => exact (hPt a).trans (by dsimp only [sessOpAnsCap]; decide)
    | ptIsZero | ptEq => change (BitCodec.encode a).length ≤ 1024; rw [encode_bool_len]; decide
    | ptEncBytes =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        change (BitCodec.encode ((encPt x).take 32)).length ≤ 1024
        rw [encode_bv8_list_len]; have := List.length_take_le 32 (encPt x); omega
    | extractPrfTag => change (BitCodec.encode a).length ≤ 1024; rw [encode_bitvec_len]; decide
    | rootExpandPrg => change (BitCodec.encode a).length ≤ 1024; rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]; decide
  · cases o with
    | spqrChainNextKey =>
        simp only [sessPrimImpl, support_pure, Set.mem_singleton_iff] at ha; subst ha
        change (BitCodec.encode (spqrChainNextKeyEval C.F x.1 x.2)).length ≤ 1024
        dsimp only [spqrChainNextKeyEval]
        rcases CryptoVerification.LibsignalSpqrV1.ChainEpochDirection.nextKeyInternal
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F) x.1 x.2 with _ | ⟨next', _, idx, mkBytes⟩
        · dsimp only; rw [encode_prod_len, encode_bool_len, encode_option_none_len]; decide
        · dsimp only
          rw [encode_prod_len, encode_bool_len, encode_option_some_len, encode_prod_len, encode_prod_len]
          dsimp only; rw [encode_bv8_list_len, encode_bitvec_len, encode_bitvec_len]
          have := List.length_take_le 32 next'; omega
    | _ => dsimp only [sessPrimAnsBudget, sessOpAnsCap] at hshort ⊢; omega
  · change (BitCodec.encode a).length ≤ 1024; rw [pk_len]; decide
  · change (BitCodec.encode a).length ≤ 1024; exact (encode_option_len_le a 512 fun p _ => hPt p).trans (by decide)
  · cases o <;> (change (BitCodec.encode a).length ≤ 1024; rw [encode_bool_len]; decide)
  · exact (hPt a).trans (by dsimp only [sessOpAnsCap]; decide)

/-! ## §2. Tag Mapping (`sessOpOfBaseTag`), `AnsPred`s, `GsuppFiniteAll`, & Sim Bridges -/

/-- Underlying `SessOp` of a primitive/sampler tag in `sessBaseIface` (`none` on challenger tags). -/
@[expose] def sessOpOfBaseTag {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Option SessOp
  | .inl ⟨.inl (.inl (.inl (.inl _))), h⟩ => nomatch h
  | .inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), _⟩ => some .ptEnc
  | .inl ⟨.inl (.inl (.inl (.inr (.inr o)))), _⟩ => some (.sym o)
  | .inl ⟨.inl (.inl (.inr o)), _⟩ => some (.grp o)
  | .inl ⟨.inl (.inr (.inl .ptDecPk)), _⟩ => some .ptDec
  | .inl ⟨.inl (.inr (.inr o)), _⟩ => some (.curve o)
  | .inl ⟨.inr o, _⟩ => some (.spqr o)
  | .inr (.inl ⟨.base .pt, _⟩) => some .samplePt
  | .inr (.inl ⟨.bool, h⟩) | .inr (.inl ⟨.index _, h⟩) | .inr (.inl ⟨.base .bv128, h⟩)
  | .inr (.inl ⟨.base .bv256, h⟩) | .inr (.inl ⟨.base .bv512, h⟩) => nomatch h
  | .inr (.inr _) => none

/-- Generic `AnsPred` on `sessBaseIface` applying `capOp (o)` on primitive/sampler tags and
`A_chal` on `.inr (.inr g₀)`. -/
@[expose] def sessAnsPred_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : WireBij W I) (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop) :
    AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) := fun g x y =>
  match g, x, y with
  | .inl g₁, x₁, y₁ =>
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI
        (match sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := I) (.inl g₁) with
         | some o => capOp o
         | none => 0) (.inl g₁) x₁ y₁
  | .inr (.inl g₂), x₂, y₂ =>
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (capOp .samplePt) (.inr (.inl g₂)) x₂ y₂
  | .inr (.inr g₀), x₀, y₀ => A_chal g₀ x₀ y₀

@[expose] def ckaChalAnsA_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capChal : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  sessAnsPred_opCap (ckaWireBij ℓ Pt) capOp fun g₀ x y =>
    sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (ckaWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y

@[expose] def prngChalAnsA_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (capChal : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) :=
  sessAnsPred_opCap (prngWireBij ℓ Pt) capOp fun g₀ x y =>
    sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (prngWireBij ℓ Pt) capChal (.inr (.inr g₀)) x y

/-- Fixed `2048`-bit challenger answer cap across all `CkaG Pt` and `PrngG Pt` tags (`0 * ℓ`,
`0 * n`, `0 * q`). -/
@[expose] def ckaPrngAnsCap : ℕ := 2048

theorem fits_ckaPrngAnsCap {w : ℕ} (hw64 : 64 ≤ w) : Fits w ckaPrngAnsCap :=
  lt_of_lt_of_le (by decide : 2048 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

/-- Every `(CkaG Pt).Range q` value encodes in `≤ 2048` bits when `Pt` encodes in `≤ 512` bits. -/
theorem cka_range_bits_le_2048 {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (q : (CkaG Pt).Domain) (a : (CkaG Pt).Range q) :
    ((OracleRangeCodec.codec (G := CkaG Pt) q).encode a).length ≤ ckaPrngAnsCap := by
  rcases q with (((q | q) | q) | q) | q
  · exact (encode_option_len_le a 1024 fun p _ => by rw [encode_prod_len]; have := hPt p.1; have := hPt p.2; omega).trans (by decide)
  · exact (encode_option_len_le a 1024 fun p _ => by rw [encode_prod_len]; have := hPt p.1; have := hPt p.2; omega).trans (by decide)
  · exact (encode_option_len_le a 1024 fun p _ => by rw [encode_prod_len]; have := hPt p.1; have := hPt p.2; omega).trans (by decide)
  · exact (encode_option_len_le a 0 fun u _ => by cases u; rfl).trans (by decide)
  · refine (encode_option_len_le a 513 fun st _ => ?_).trans (by decide)
    cases st with
    | pub h => change (BitCodec.encode (Sum.inl h : Pt ⊕ BitVec 256)).length ≤ 513; rw [encode_sum_inl_len]; have := hPt h; omega
    | exp x => change (BitCodec.encode (Sum.inr x : Pt ⊕ BitVec 256)).length ≤ 513; rw [encode_sum_inr_len, encode_bitvec_len]; omega

/-- Every `(PrngG Pt).Range q` value encodes in `≤ 2048` bits unconditionally. -/
theorem prng_range_bits_le_2048 {Pt : Type} [BitCodec Pt]
    (q : (PrngG Pt).Domain) (a : (PrngG Pt).Range q) :
    ((OracleRangeCodec.codec (G := PrngG Pt) q).encode a).length ≤ ckaPrngAnsCap := by
  rcases q with ((q | q) | q) | q
  · exact (encode_option_len_le a 256 fun v _ => (encode_bitvec_len 256 v).le).trans (by decide)
  · exact (encode_option_len_le a 256 fun v _ => (encode_bitvec_len 256 v).le).trans (by decide)
  · exact (encode_option_len_le a 512 fun _ _ => by rw [encode_prod_len, encode_bitvec_len, encode_bitvec_len]).trans (by decide)
  · exact (encode_option_len_le a 256 fun v _ => (encode_bitvec_len 256 v).le).trans (by decide)

/-- Unconditional `ckaChalAnsA_opCap … ckaPrngAnsCap` for every `CkaG Pt` answer (including
`default`, `CKATag.corr`, etc.) under `∀ p : Pt, (BitCodec.encode p).length ≤ 512`. -/
theorem cka_chalAns_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (capOp : SessOp → ℕ) (g₀ : CKATag)
    (x : ((ckaTargetIface ℓ Pt).dom g₀).denote)
    (y : (CkaG Pt).Range ((ckaWireBij ℓ Pt).toQ g₀ x)) :
    ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) capOp ckaPrngAnsCap (.inr (.inr g₀)) x
      ((ckaWireBij ℓ Pt).ansBack g₀ x y) := by
  change ((OracleRangeCodec.codec (G := CkaG Pt) _).encode
    ((ckaWireBij ℓ Pt).ansFwd g₀ x ((ckaWireBij ℓ Pt).ansBack g₀ x y))).length ≤ ckaPrngAnsCap
  rw [(ckaWireBij ℓ Pt).fwd_back g₀ x y]
  exact cka_range_bits_le_2048 hPt _ y

/-- Unconditional `prngChalAnsA_opCap … ckaPrngAnsCap` for every `PrngG Pt` answer (including
`default`). -/
theorem prng_chalAns_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (capOp : SessOp → ℕ) (g₀ : PRNGTag)
    (x : ((prngTargetIface ℓ Pt).dom g₀).denote)
    (y : (PrngG Pt).Range ((prngWireBij ℓ Pt).toQ g₀ x)) :
    prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) capOp ckaPrngAnsCap (.inr (.inr g₀)) x
      ((prngWireBij ℓ Pt).ansBack g₀ x y) := by
  change ((OracleRangeCodec.codec (G := PrngG Pt) _).encode
    ((prngWireBij ℓ Pt).ansFwd g₀ x ((prngWireBij ℓ Pt).ansBack g₀ x y))).length ≤ ckaPrngAnsCap
  rw [(prngWireBij ℓ Pt).fwd_back g₀ x y]
  exact prng_range_bits_le_2048 _ y

@[expose] def fsChalAnsA_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ) (capNat : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  sessAnsPred_opCap (fsaeadHeaderWireBij ℓ Pt) capOp fun g₀ x y =>
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w 0 capTag capNat (.inr (.inr g₀)) x y

@[expose] def fig8ChalAnsA_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) (capNat : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmWireBij ℓ Pt) capOp fun g₀ x y =>
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w 0 capTag capNat (.inr (.inr g₀)) x y

@[expose] def dfChalAnsA_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ) :
    AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  sessAnsPred_opCap (fig8SmDFWireBij ℓ Pt) capOp fun g₀ x y =>
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w 0 capTag capNat (.inr (.inr g₀)) x y

section WireLeHelper

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem sessAnsPred_opCap_wire_le [BitCodec Pt] {capMax : ℕ}
    {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {capOp : SessOp → ℕ} (hcap : ∀ o, capOp o ≤ capMax)
    {A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop}
    (hChal : ∀ g₀ x y, A_chal g₀ x y →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI capMax (.inr (.inr g₀)) x y)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x y)
    (hy : sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI capOp A_chal g x y) :
    sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capMax g x y := by
  rcases g with g₁ | (g₂ | g₀)
  · dsimp only [sessAnsPred_opCap] at hy
    cases h : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) (.inl g₁) with
    | none => rw [h] at hy; exact le_trans hy (Nat.zero_le _)
    | some o => rw [h] at hy; exact le_trans hy (hcap o)
  · exact le_trans hy (hcap .samplePt)
  · exact hChal g₀ x y hy

end WireLeHelper

theorem cka_gsuppFiniteAll_opCap {ℓ capChal capMax : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} (hOp : ∀ o, capOp o ≤ capMax) (hCh : capChal ≤ capMax)
    (f : SampFn (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f)
      (ckaChalAnsA_opCap capOp capChal) :=
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA (cap := capMax)
    hLawfulPt (lawful_ckaG_sigma Pt hLawfulPt) ckaG_sigma_split (ckaWireBij ℓ Pt) f
    (sessAnsPred_opCap_wire_le (ckaWireBij ℓ Pt) hOp fun _ _ _ hy => le_trans hy hCh)

theorem prng_gsuppFiniteAll_opCap {ℓ capChal capMax : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} (hOp : ∀ o, capOp o ≤ capMax) (hCh : capChal ≤ capMax)
    (f : SampFn (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f)
      (prngChalAnsA_opCap capOp capChal) :=
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA (cap := capMax)
    hLawfulPt (lawful_prngG_sigma Pt hLawfulPt) prngG_sigma_split (prngWireBij ℓ Pt) f
    (sessAnsPred_opCap_wire_le (prngWireBij ℓ Pt) hOp fun _ _ _ hy => le_trans hy hCh)

theorem fs_gsuppFiniteAll_opCap {ℓ w capNat capMax : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} (hOp : ∀ o, capOp o ≤ capMax)
    (capTag : FSAEADTag → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI
        (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fsChalAnsA_opCap w capOp capTag capNat) :=
  let top := max capMax (max (capTag .tr) (max (capTag .ch)
    (max (capTag .cs) (max (capTag .cr) (max (capTag .dl) (capTag .ij))))))
  gsuppFiniteAll_of_lawfulSigma_sessWireAnsA (cap := top)
    hLawfulPt (lawful_fsG_sigma Pt ℓ hLawfulPt) fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) f
    (sessAnsPred_opCap_wire_le (fsaeadHeaderWireBij ℓ Pt) (fun o => le_trans (hOp o) (le_max_left _ _))
      fun g₀ _ _ hy => by cases g₀ <;> exact le_trans hy.1 (by omega))

theorem f8_gsuppFiniteAll_opCap {ℓ w capNat capMax : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} (hOp : ∀ o, capOp o ≤ capMax)
    (capTag : SMTag → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f)
      (fig8ChalAnsA_opCap w capOp capTag capNat) :=
  let top := max capMax (max (capTag .tr) (max (capTag .ch) (max (capTag .dl) (max (capTag .ij) (capTag .cr)))))
  f8_gsuppFiniteAll_of_wire_cr (capMax := top)
    (A := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capOp capTag capNat)
    hLawfulPt f
    (sessAnsPred_opCap_wire_le (fig8SmWireBij ℓ Pt) (fun o => le_trans (hOp o) (le_max_left _ _))
      fun g₀ _ _ hy => by cases g₀ <;> exact le_trans hy.1 (by omega))
    (fun _ _ s hy ha => hy.2.2.2 s ha)

theorem df_gsuppFiniteAll_opCap {ℓ w capNat capMax : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {capOp : SessOp → ℕ} (hOp : ∀ o, capOp o ≤ capMax)
    (capTag : SMTagDF → ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)) f)
      (dfChalAnsA_opCap w capOp capTag capNat) :=
  let top := max capMax (max (capTag .tr) (max (capTag .ch) (max (capTag .dl)
    (max (capTag .ij) (max (capTag .df) (capTag .cr))))))
  fun oa => df_gsuppFiniteAll_of_wire_cr (capMax := top)
    (A := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capOp capTag capNat)
    hLawfulPt f
    (sessAnsPred_opCap_wire_le (fig8SmDFWireBij ℓ Pt) (fun o => le_trans (hOp o) (le_max_left _ _))
      fun g₀ _ _ hy => by cases g₀ <;> exact le_trans hy.1 (by omega))
    (fun _ _ s hy ha => hy.2.2.2 s ha) oa

section SimHolesHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem sessBase_apply_wire_local {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g' : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g').denote)
    {P_ans : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g').denote → Prop}
    {F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
      (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop}
    (h : ∀ u : (sessPrimSpec ℓ Pt + W).Range
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x'),
      F (.inr ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g' x')) u →
      P_ans ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).ansBack g' x' u)) :
    ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range
        ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x'),
      F ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x') u →
      P_ans ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec g' x' u) := by
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
  change ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range (J.enc g' x'),
    F (J.enc g' x') u → P_ans (J.dec g' x' u)
  have hi : J.enc g' x' = .inr (B.toQ g' x') := B.enc_eq g' x'
  have hdec : HEq (J.dec g' x') (B.ansBack g' x') := B.dec_heq g' x'
  revert hdec; generalize J.dec g' x' = dec; revert dec
  generalize J.enc g' x' = i at hi ⊢; subst hi
  intro dec hdec; rw [eq_of_heq hdec]; exact h

private theorem sessBase_toQ_inl_op {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₁ : _) (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) (.inl g₁) = some pq.1 ∧
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x' = .inl pq := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  all_goals exact ⟨_, rfl, rfl⟩

private theorem sessBase_toQ_smp_op {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₂ : _) (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inr (.inl g₂))).denote) :
    sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (I := I) (.inr (.inl g₂)) = some .samplePt ∧
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inl g₂)) x' =
      .inl ⟨.samplePt, ()⟩ := by
  rcases g₂ with ⟨s, h⟩
  rcases s with _ | _ | (_ | _ | _ | _)
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact ⟨rfl, rfl⟩

end SimHolesHelpers

/-- **`SessAdvUnliftSimHoles` constructor from `RedHolesRB 35` at `sessOpAnsCap ℓ`** (generalizing
`SessLiftSOK.sessAdvSimHoles_of_redHolesRB` to per-`SessOp` primitive caps). -/
theorem sessAdvSimHoles_of_redHolesRB_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I) (g : GameWireCodec G)
    {w qF : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : G.Domain → Prop)
    (InvN' : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop)
    (hRB :
      let hw0 : 0 < w := by omega
      let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none (aEnc ℓ Pt) Ans Q_in p.E (reSampEC f p.EC)
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) p.rc
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT (reSampI J f)))
        InvN' Reach () qF)
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
      Ans g' x' y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI g w qF AdvOK p R where
  hw0 := by omega
  hB28 := by omega
  hw := by omega
  holes := by
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    have hPrimStep : ∀ (g' : J.Tag) (x' : (J.dom g').denote) (pq : SessPrimQuery ℓ Pt)
        (F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
          (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop),
        sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) (I := I) g' = some pq.1 →
        B.toQ g' x' = .inl pq →
        (∀ v : (sessPrimSpec ℓ Pt).Range pq, F (.inr (.inl pq)) v →
          ((instBitCodecSessCod ℓ Pt pq.1).encode v).length ≤ sessOpAnsCap ℓ pq.1) →
        ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'), F (.inr (B.toQ g' x')) u →
          Ans g' x' (B.ansBack g' x' u) := by
      intro g' x' pq F hop hpq hlen u hu
      refine hPrimA g' x' _ pq.1 hop ?_
      have hfb := B.fwd_back g' x' u
      change (Fig8ExtCode.primAddAnsBits (B.toQ g' x') (B.ansFwd g' x' (B.ansBack g' x' u))).length ≤ sessOpAnsCap ℓ pq.1
      rw [hfb]; clear hfb; revert u hu
      change ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'), F (.inr (B.toQ g' x')) u →
        (Fig8ExtCode.primAddAnsBits (B.toQ g' x') u).length ≤ sessOpAnsCap ℓ pq.1
      rw [hpq]; exact hlen
    have hSimPrim : ∀ (pq : SessPrimQuery ℓ Pt) (v : (sessPrimSpec ℓ Pt).Range pq),
        v ∈ support (P.simAdv W (.inr (.inl pq))) →
        ((instBitCodecSessCod ℓ Pt pq.1).encode v).length ≤ sessOpAnsCap ℓ pq.1 := by
      intro pq v hv
      change v ∈ support (liftM (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) : OracleComp (unifSpec + W) _) at hv
      rw [← liftComp_eq_liftM, support_liftComp] at hv
      exact sessPrimImpl_ans_bits_le_opCap ℓ Pt hPt C K Dh encPt encT decT lam pq v hv
    refine ⟨aEnc ℓ Pt, Ans, Q_in, fun _ _ => True, InvN', Reach, hRB,
      compQFit_true (I := reSampI J f) Ans R_re.init (.cons () .nil),
      fun _ t s _ _ _ => compQFit_true (I := reSampI J f) Ans R_re.handle (.cons s (.cons (Cd.qenc t) .nil)),
      fun _ s b _ _ => compQFit_true (I := reSampI J f) Ans R_re.finish (.cons s (.cons b .nil)),
      ?_, ?_, ?_, fun g₀ x' _ y hy => hChWFit g₀ x' y hy, hAdv⟩
    · intro g' x' _
      refine sessBase_apply_wire_local hI g' x' (F := fun i u => u = advDflt ℓ Pt W i)
        (fun u hu => ?_) (advDflt ℓ Pt W (J.enc g' x')) rfl
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hop, hpq⟩ := sessBase_toQ_inl_op hI g₁ x'
        exact hPrimStep (.inl g₁) x' pq (fun i v => v = advDflt ℓ Pt W i) hop hpq
          (fun _ hv => by subst hv; exact sessPrimDefault_ans_bits_le_opCap ℓ Pt hPt pq.1) u hu
      · obtain ⟨hop, hpq⟩ := sessBase_toQ_smp_op hI g₂ x'
        exact hPrimStep (.inr (.inl g₂)) x' ⟨.samplePt, ()⟩ (fun i v => v = advDflt ℓ Pt W i) hop hpq
          (fun _ hv => by subst hv; exact sessPrimDefault_ans_bits_le_opCap ℓ Pt hPt .samplePt) u hu
      · subst hu; exact hChDflt g₀ x'
    · intro g₁ x' _ u hu
      obtain ⟨pq, hop, hpq⟩ := sessBase_toQ_inl_op hI g₁ x'
      exact sessBase_apply_wire_local hI (.inl g₁) x' (F := fun i v => v ∈ support (P.simAdv W i))
        (hPrimStep (.inl g₁) x' pq (fun i v => v ∈ support (P.simAdv W i)) hop hpq (hSimPrim pq)) u hu
    · intro g₂ x' _ u hu
      obtain ⟨hop, hpq⟩ := sessBase_toQ_smp_op hI g₂ x'
      exact sessBase_apply_wire_local hI (.inr (.inl g₂)) x' (F := fun i v => v ∈ support (P.simAdv W i))
        (hPrimStep (.inr (.inl g₂)) x' ⟨.samplePt, ()⟩ (fun i v => v ∈ support (P.simAdv W i)) hop hpq
          (hSimPrim ⟨.samplePt, ()⟩)) u hu

/-- **`DFSimPkg → SessAdvUnliftSimHoles` assembly at `sessOpAnsCap ℓ`** (drop-in counterpart of
`OuterDFDeliverForgeLift.dfSimPkg_to_sessAdvSimHoles`). -/
theorem dfSimPkg_to_sessAdvSimHoles_opCap {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    (AdvOK : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool → Prop)
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (hp :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      let cc := fig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
      p.B = 35 ∧ p.E = E_sess ∧ reSampEC f p.EC = EC_re ∧
        p.rc = nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT R₀))))
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : dfStepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      LayoutOK FB HB dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E_sess EC_re
        R_re.init) ∧
      LayoutOK FB HB dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E_sess EC_re
        R_re.handle) ∧
      LayoutOK FB HB dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E_sess EC_re
        R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y →
      Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qFuel ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI (gameOf (Fig8DFG Pt ℓ)) w qFuel AdvOK p
      (fig8ToSessOps K decT R₀) := by
  let hw0 : 0 < w := by omega
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨hpB, hpE, hpEC, hprc⟩ := hp
  have hRB := (dfSimPkg_to_natCodecHolesRB hw64 hw192 hLawfulPt hPt hI R₀ pkg hGen hQin hQMaxFit
    htD htS_min htS hLay hWidth hΔ).toRB (by decide) (by omega)
  exact sessAdvSimHoles_of_redHolesRB_opCap hI (gameOf (Fig8DFG Pt ℓ)) hw64 hw192 AdvOK
    p hpB (fig8ToSessOps K decT R₀) Ans Q_in
    (fun k snap s => InvN w (aEnc ℓ Pt) HB Δ qFuel R₀.σ k snap s) pkg.Reach
    (by dsimp only; rw [hpB, hpE, hpEC, hprc]; exact hRB) hPrimA hPt512 hChDflt hChWFit hAdv


/-! ## §3. Per-`SessOp` `mkSessQueryCodeOfChal_opCap` & `mkSessQueryCodeAll_opCap` -/

/-- Per-`SessOp` flat-primitive `QueryCode` on `sessBaseIface`, evaluating both `pqLenGuardBlk` and
`primTagXQCap` at `capOp o` for each primitive/sampler tag `o : SessOp`. -/
@[expose] def mkSessQueryCodeOfChal_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let capAt (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => capOp o | none => 0
  { gQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).gQ g
    lQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).lQ g
    rQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).rQ g
    XQ := fun g => (mkSessQueryCodeOfChal_cap hI w hw0 (capAt g) chalQC).XQ g }

/-- Per-`SessOp` all-tag `QueryCode` on `sessBaseIface` (including `.spqr .spqrChainAddEpoch`),
evaluating both `pqLenGuardBlk` and `primTagXQCap` at `capOp o` for each `o : SessOp`. -/
@[expose] def mkSessQueryCodeAll_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (chalQC : QueryCode I) :
    QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) :=
  let capAt (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => capOp o | none => 0
  { gQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).gQ g
    lQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).lQ g
    rQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).rQ g
    XQ := fun g => (mkSessQueryCodeAll_cap hI w hw0 (capAt g) chalQC).XQ g }

theorem mkSessQueryCodeOfChal_opCap_queryR {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {capOp : SessOp → ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (hChal : ∀ g₀ : I.Tag, chalQC.rQ g₀ + 2 ≤ C_R) :
    QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) where
  req_le g :=
    (mkSessQueryCodeOfChal_queryR (cap := match sessOpOfBaseTag g with | some o => capOp o | none => 0)
      hw0 hC hI chalQC hChal).req_le g

theorem mkSessQueryCodeAll_opCap_queryR {ℓ w C_R : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hC : 3 ≤ C_R)
    {capOp : SessOp → ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I) (hChal : ∀ g₀ : I.Tag, chalQC.rQ g₀ + 2 ≤ C_R) :
    QueryR C_R
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)) where
  req_le g :=
    (mkSessQueryCodeAll_queryR (primCap := match sessOpOfBaseTag g with | some o => capOp o | none => 0)
      hw0 hC hI chalQC hChal).req_le g

/-- **Universal primitive-tag `QueryCodeOKOn` for `mkSessQueryCodeOfChal_opCap`.** -/
theorem mkSessQueryCodeOfChal_opCap_okOn {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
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
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ChalTargetPrimOK (B := B) hw0 hI A chalQC M) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true)
      (reSampQC f (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)) hU
  · exact nomatch h
  · exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 (hcap .ptEnc) hPt hLawful hSplitW hI M
      (.inl ⟨.inl (.inl (.inl (.inr (.inl .ptEncPk)))), h⟩)
      (fun x y => hAprim _ x y .ptEnc rfl) rfl rfl (ptEncDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (fun _ y => (sLay_layEnc PK _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 (hcap (.sym o)) hPt hLawful hSplitW hI M
      (.inl ⟨.inl (.inl (.inl (.inr (.inr o)))), h⟩)
      (fun x y => hAprim _ x y (.sym o) rfl) (symCod_adm o) (by cases o <;> rfl)
      (symOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (fun _ y => (symCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 (hcap (.grp o)) hPt hLawful hSplitW hI M
      (.inl ⟨.inl (.inl (.inr o)), h⟩)
      (fun x y => hAprim _ x y (.grp o) rfl) (grpCod_adm o) (by cases o <;> rfl)
      (grpOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o) (fun _ y => (grpCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 (hcap .ptDec) hPt hLawful hSplitW hI M
      (.inl ⟨.inl (.inr (.inl .ptDecPk)), h⟩)
      (fun x y => hAprim _ x y .ptDec rfl) rfl rfl (ptDecDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) (fun _ y => (sLay_layEnc (.opt PtT) _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · cases o with
    | decEncCheck =>
        exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hw0 (hcap (.curve .decEncCheck)) hPt hLawful hSplitW hI M
          (.inl ⟨.inl (.inr (.inr .decEncCheck)), h⟩) (fun x y => hAprim _ x y (.curve .decEncCheck) rfl) rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck)
          (fun _ y => (sLay_layEnc .bool _ y).symm)) (fun _ => Nat.le_add_left _ _)
    | checkRatchetKeyOnCurve =>
        exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) hw0 (hcap (.curve .checkRatchetKeyOnCurve)) hPt hLawful hSplitW hI M
          (.inl ⟨.inl (.inr (.inr .checkRatchetKeyOnCurve)), h⟩)
          (fun x y => hAprim _ x y (.curve .checkRatchetKeyOnCurve) rfl) rfl rfl
          (curveOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve)
          (fun _ y => (sLay_layEnc .bool _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · have ho : spqrOpFlat o = true := hU
    dsimp only [reSampQC, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap, mkSessQueryCodeOfChal, sessOpOfBaseTag]
    simp only [ho, ↓reduceDIte]
    exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 (hcap (.spqr o)) hPt hLawful hSplitW hI M
      (.inl ⟨.inr o, h⟩)
      (fun x y => hAprim _ x y (.spqr o) rfl) (spqrCod_adm o) (by cases o <;> rfl)
      (spqrFlatOpDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho)
      (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho) (fun _ y => (spqrCod_layEnc o _ y).symm))
      (fun _ => Nat.le_add_left _ _)
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hw0 (hcap .samplePt) hPt hLawful hSplitW hI M
        (.inr (.inl ⟨.base .pt, h⟩))
        (fun x y => hAprim _ x y .samplePt rfl) rfl rfl (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun x => by cases x; exact samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ())
        (fun _ y => (sLay_layEnc PtT _ y).symm)) (fun _ => Nat.le_add_left _ _)
  · exact hChal.chal_ok g₀

section EqOfChalHelper

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

private theorem mkSessQueryCodeAll_opCap_eq_ofChal {w : ℕ} (hw0 : 0 < w)
    (capOp : SessOp → ℕ) (hI : WireBij W I) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (hflat : sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g = true) :
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).gQ g = (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).gQ g ∧
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).lQ g = (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).lQ g ∧
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).rQ g = (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).rQ g ∧
    (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC).XQ g = (mkSessQueryCodeOfChal_opCap hI w hw0 capOp chalQC).XQ g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · cases o <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · cases o <;> first | exact Bool.noConfusion hflat | exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

end EqOfChalHelper

/-- **Universal all-tag `QueryCodeOKOn` for `mkSessQueryCodeAll_opCap`.** -/
theorem mkSessQueryCodeAll_opCap_ok {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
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
    (A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hAprim : ∀ g x y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g = some o →
      (A g x y ↔ sessWireAnsA hI (capOp o) g x y))
    (chalQC : QueryCode I) (M : RAMMacros)
    (hChal : ChalTargetPrimOK (B := B) hw0 hI A chalQC M) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) A B (fun _ => True)
      (reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 capOp chalQC)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have hFlat := mkSessQueryCodeOfChal_opCap_okOn (B := B) hw0 hcap hPt hLawful hSplitW hI hAprim chalQC M hChal
  intro g _
  by_cases hfl : sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g = true
  · obtain ⟨h1, h2, h3, h4⟩ := mkSessQueryCodeAll_opCap_eq_ofChal hw0 capOp hI chalQC g hfl
    have hfg := hFlat g hfl
    dsimp only [reSampQC] at hfg ⊢
    rwa [h1, h2, h3, h4]
  · rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
    · exact nomatch h
    · exact absurd rfl hfl
    · exact absurd rfl hfl
    · exact absurd rfl hfl
    · exact absurd rfl hfl
    · exact absurd rfl hfl
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl hfl
      subst ho'
      exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hw0 (hcap (.spqr .spqrChainAddEpoch)) hPt hLawful
        hSplitW hI M (.inl ⟨.inr .spqrChainAddEpoch, h⟩) (fun x y => hAprim _ x y (.spqr .spqrChainAddEpoch) rfl)
        (spqrCod_adm .spqrChainAddEpoch) rfl (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (spqrChainAddEpochDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false])
        (fun _ y => (spqrCod_layEnc .spqrChainAddEpoch _ y).symm)) (fun _ => Nat.le_add_left _ _)
    · exact absurd rfl hfl
    · exact absurd rfl hfl

/-- Per-tag `XQ + 6` bound for `mkSessQueryCodeOfChal_opCap` on flat primitive/sampler tags. -/
theorem mkSessQueryCodeOfChal_opCap_prim_XQ_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hw0 : 0 < w) (capOp : SessOp → ℕ) (chalQC : QueryCode I)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (o : SessOp) (ho : sessOpOfBaseTag g = some o)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote) :
    (mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI w hw0 capOp chalQC).XQ g x + 6 ≤
      97 * (BitCodec.encode
        ((sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ g x)).length +
        (3002 * capOp o + w + 8000) := by
  have hne : ∀ g₀, g ≠ .inr (.inr g₀) := fun g₀ hg => by subst hg; cases ho
  dsimp only [mkSessQueryCodeOfChal_opCap]; rw [ho]
  exact mkSessQueryCodeOfChal_cap_prim_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (cap := capOp o) hI hw0 chalQC g hne x


/-! ## §4. Concrete `*_opCap` `QueryCode`s & `RedGenOK1 35` Across C7 & C8 -/

private theorem sLay_lpub_plain_layEnc {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT) (adm_noTbl (.prod lpubT PlainT) rfl)) p =
      BitCodec.encode (lpubOfV p.1, p.2) := by
  rcases p with ⟨pv, m⟩
  rw [sLay, Computational.Proofs.WordRAM.Native.DesComb.layEnc_prod, sLay_lpub_layEnc _ pv,
    sLay_layEnc PlainT _ m]; rfl

private theorem fsHdrAns_layEnc_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    Fig8ExtCode.primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀) (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.lctT) _
        ReductionDsl.lctOfV (sLay_lct_layEnc _) y).symm
  | cs =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.fsSendStT) _
        ReductionDsl.fsSendStOfV (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt)
        (msgT := .prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT)
        (adm_noTbl (.prod ReductionDsl.fsSendStT ReductionDsl.fsRecvStT) rfl)
        (fun (ss, rs) => (ReductionDsl.fsSendStOfV ss, ReductionDsl.fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by
          rw [sLay, Computational.Proofs.WordRAM.Native.DesComb.layEnc_prod, sLay_fsSendSt_layEnc _ ss,
            sLay_fsRecvSt_layEnc _ rs]; rfl) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ReductionDsl.fsRrT (.prod lpubT PlainT))
        _ (ReductionDsl.fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) sLay_lpub_plain_layEnc) y).symm

private theorem fig8SmAns_layEnc_ne_cr_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTag) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (y : ((fig8SmIface ℓ Pt).cod g₀).denote) :
    Fig8ExtCode.primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8G Pt ℓ)
        (.inr (fig8ToQ ℓ Pt g₀ x)) (fig8AnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIface ℓ Pt).cod g₀) (adm_noTbl _ (fig8Cod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) sLay_lpub_plain_layEnc) y).symm
  | cr => exact absurd rfl hne

private theorem fig8SmDFAns_layEnc_ne_cr_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [SampleableType Pt] (g₀ : SMTagDF) (hne : g₀ ≠ .cr)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (y : ((fig8SmIfaceDF ℓ Pt).cod g₀).denote) :
    Fig8ExtCode.primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := Fig8DFG Pt ℓ)
        (.inr (fig8DFToQ ℓ Pt g₀ x)) (fig8DFAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLay ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod g₀) (adm_noTbl _ (fig8DFCod_adm_ne_cr g₀ hne))) y := by
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fig8CtT) _ fig8CtOfV (sLay_fig8Ct_layEnc _) y).symm
  | dl | ij | df =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := smRrT (.prod lpubT PlainT)) _
        (smRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_smRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) sLay_lpub_plain_layEnc) y).symm
  | cr => exact absurd rfl hne

/-- Tight challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`) with `ndesTD65` (`67 * capTag g₀`)
on `.tr | .ch | .dl | .ij` and `OuterDFChalAt.f8ChalQC_at.XQ .cr` (`bPost w = 35`) on `.cr`. -/
@[expose] def f8ChalQC_tight35 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIface ℓ Pt) :=
  let base := f8ChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let crBase := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := fun | .cr => crBase.XQ .cr | g₀ => base.XQ g₀ }

/-- Tight challenger `QueryCode` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`) with `ndesTD65`
(`67 * capTag g₀`) on `.tr | .ch | .dl | .ij | .df` and `dfChalQC_at.XQ .cr` (`bPost w = 35`) on
`.cr`. -/
@[expose] def dfChalQC_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (w : ℕ) (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let base := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
  let xq : (g₀ : SMTagDF) → ((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ
    | .tr => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .tr
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .tr (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .tr x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .tr
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .tr) hnt) w (capTag .tr) + 12
    | .ch => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ch
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ch (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ch x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ch
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ch) hnt) w (capTag .ch) + 12
    | .dl => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .dl
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .dl (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .dl x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .dl
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .dl) hnt) w (capTag .dl) + 12
    | .ij => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .ij
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .ij (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .ij x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .ij
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .ij) hnt) w (capTag .ij) + 12
    | .df => fun x =>
        let S0 := fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .df
        let hnt := adm_noTbl _ (fig8DFCod_adm_ne_cr (ℓ := ℓ) (Pt := Pt) .df (by decide))
        let Lx := (BitCodec.encode (.inr (fig8DFToQ ℓ Pt .df x) :
          (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain)).length + capTag .df
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD65 (sLayPt ℓ Pt ((fig8SmIfaceDF ℓ Pt).cod .df) hnt) w (capTag .df) + 12
    | .cr => base.XQ .cr
  { gQ := base.gQ, lQ := base.lQ, rQ := base.rQ, XQ := xq }

@[expose] def ckaSessQueryCode_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) :=
  let baseChal := mkNativeChalQueryCode (ckaWireBij ℓ Pt) ckaCod_adm w hw0 capChal
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
  let chal : QueryCode (ckaTargetIface ℓ Pt) :=
    { gQ := baseChal.gQ, lQ := baseChal.lQ, rQ := baseChal.rQ,
      XQ := fun g₀ x =>
        let S0 := ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let Lx := (BitCodec.encode (.inr ((ckaWireBij ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + capChal
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt ((ckaTargetIface ℓ Pt).cod g₀) (adm_noTbl _ (ckaCod_adm g₀))) w capChal + 12 }
  mkSessQueryCodeOfChal_opCap (ckaWireBij ℓ Pt) w hw0 capOp chal

@[expose] def prngSessQueryCode_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capChal : ℕ) :
    QueryCode (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) :=
  let baseChal := mkNativeChalQueryCode (prngWireBij ℓ Pt) prngCod_adm w hw0 capChal
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true])
  let chal : QueryCode (prngTargetIface ℓ Pt) :=
    { gQ := baseChal.gQ, lQ := baseChal.lQ, rQ := baseChal.rQ,
      XQ := fun g₀ x =>
        let S0 := prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
        let Lx := (BitCodec.encode (.inr ((prngWireBij ℓ Pt).toQ g₀ x) :
          (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + capChal
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt ((prngTargetIface ℓ Pt).cod g₀) (adm_noTbl _ (prngCod_adm g₀))) w capChal + 12 }
  mkSessQueryCodeOfChal_opCap (prngWireBij ℓ Pt) w hw0 capOp chal

@[expose] def fsSessQueryCode_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) :
    QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (fsaeadHeaderWireBij ℓ Pt) w hw0 capOp (fsChalQC_tight w hw0 capTag capNat)


@[expose] def f8SessQueryCode_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp (f8ChalQC_tight35 w hw0 capTag capNat)

@[expose] def dfSessQueryCode_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeOfChal_opCap (fig8SmDFWireBij ℓ Pt) w hw0 capOp (dfChalQC_tight w hw0 capTag capNat)

@[expose] def f8SessQueryCodeAll_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) :=
  mkSessQueryCodeAll_opCap (fig8SmWireBij ℓ Pt) w hw0 capOp (f8ChalQC_tight35 w hw0 capTag capNat)

@[expose] def dfSessQueryCodeAll_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt}
    (w : ℕ) (hw0 : 0 < w) (capOp : SessOp → ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) :
    QueryCode (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) :=
  mkSessQueryCodeAll_opCap (fig8SmDFWireBij ℓ Pt) w hw0 capOp (dfChalQC_tight w hw0 capTag capNat)

theorem f8ChalQC_tight35_ok_opCap {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat) (f8ChalQC_tight35 w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
    let step (t : SMTag) (hne : t ≠ .cr)
        (hA : ∀ x y, fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w capOp capTag capNat (.inr (.inr t)) x y ↔
          sessWireAnsA (fig8SmWireBij ℓ Pt) (capTag t) (.inr (.inr t)) x y ∧
            Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w (aEnc ℓ Pt) ((fig8SmIface ℓ Pt).cod t) y ∧
            Computational.Proofs.WordRAM.Session.LinkSlices.NatLeavesLt (capNat + 1) ((fig8SmIface ℓ Pt).cod t) y) :=
      sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hw0 (hcapTag t) hcapNat hPt hL fig8G_sigma_split
        (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr t))
        (fig8Cod_adm_ne_cr t hne) hA (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] t)
        (fig8SmChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 t)
        (fig8SmAns_layEnc_ne_cr_opCap t hne)
    cases g₀ with
    | cr =>
      exact f8ChalQC_at_cr_primOKC (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (A := fig8ChalAnsA_opCap w capOp capTag capNat) hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M
    | tr => exact PrimOKC.mono_time (step .tr (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _
    | ch => exact PrimOKC.mono_time (step .ch (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _
    | dl => exact PrimOKC.mono_time (step .dl (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _
    | ij => exact PrimOKC.mono_time (step .ij (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _

theorem dfChalQC_tight_ok_opCap {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat) (dfChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt)
    let step (t : SMTagDF) (hne : t ≠ .cr)
        (hA : ∀ x y, dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w capOp capTag capNat (.inr (.inr t)) x y ↔
          sessWireAnsA (fig8SmDFWireBij ℓ Pt) (capTag t) (.inr (.inr t)) x y ∧
            Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w (aEnc ℓ Pt) ((fig8SmIfaceDF ℓ Pt).cod t) y ∧
            Computational.Proofs.WordRAM.Session.LinkSlices.NatLeavesLt (capNat + 1) ((fig8SmIfaceDF ℓ Pt).cod t) y) :=
      sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) hw0 (hcapTag t) hcapNat hPt hL fig8DFG_sigma_split
        (fig8SmDFWireBij ℓ Pt) (A := dfChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr t))
        (fig8DFCod_adm_ne_cr t hne) hA (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] t)
        (fig8SmDFChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 t)
        (fig8SmDFAns_layEnc_ne_cr_opCap t hne)
    cases g₀ with
    | cr =>
      exact dfChalQC_at_cr_primOKC (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam)
        (A := dfChalAnsA_opCap w capOp capTag capNat) hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M
    | tr => exact PrimOKC.mono_time (step .tr (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _
    | ch => exact PrimOKC.mono_time (step .ch (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _
    | dl => exact PrimOKC.mono_time (step .dl (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _
    | ij => exact PrimOKC.mono_time (step .ij (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _
    | df => exact PrimOKC.mono_time (step .df (by decide) fun _ _ => Iff.rfl) fun _ => Nat.le_add_left _ _

theorem fsChalQC_tight_ok_opCap {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap w capOp capTag capNat) (fsChalQC_tight w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL : LawfulBitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain :=
      lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt)
    exact PrimOKC.mono_time (sessTag_primOKC_capNat_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fsG_sigma_split
      (fsaeadHeaderWireBij ℓ Pt) (A := fsChalAnsA_opCap w capOp capTag capNat) M (.inr (.inr g₀))
      (fsaeadHeaderCod_adm g₀) (fun _ _ => Iff.rfl)
      (fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
      (fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
      (fsHdrAns_layEnc_opCap g₀)) (fun _ => Nat.le_add_left _ _)

section PrimIffHelper

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private theorem sessAnsPred_opCap_prim_iff {ιW : Type} {W : OracleSpec ιW} [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (capOp : SessOp → ℕ)
    (A_chal : (g₀ : I.Tag) → (I.dom g₀).denote → (I.cod g₀).denote → Prop)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (x y) (o : SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := I) g = some o) :
    sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) hI capOp A_chal g x y ↔
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (capOp o) g x y := by
  rcases g with g₁ | (g₂ | g₀)
  · dsimp only [sessAnsPred_opCap]; rw [ho]
  · obtain ⟨hop, _⟩ := sessBase_toQ_smp_op (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI g₂ x
    rw [hop] at ho; injection ho with hEq; subst hEq; rfl
  · cases ho

end PrimIffHelper

theorem ckaSessQueryCode_opCap_okOn {ℓ w capChal B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (ckaChalAnsA_opCap capOp capChal) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := ckaTargetIface ℓ Pt) g = true)
      (reSampQC f (ckaSessQueryCode_opCap w hw0 capOp capChal)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
    ckaG_sigma_split (ckaWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff (ckaWireBij ℓ Pt) capOp _) _ M ⟨fun g₀ => ?_⟩
  intro _ _ _
  refine PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hcapChal hPt (cka_primAdd_domain ℓ Pt hLawfulPt)
    ckaG_sigma_split (ckaWireBij ℓ Pt) (A := ckaChalAnsA_opCap capOp capChal) M (.inr (.inr g₀))
    (fun _ _ => Iff.rfl) (ckaCod_adm g₀) (by cases g₀ <;> rfl)
    (ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀) fun _ y => ?_) (fun _ => Nat.le_add_left _ _)
  cases g₀ with
  | send => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .send) _ y).symm
  | sendBad => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .sendBad) _ y).symm
  | chall => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .chall) _ y).symm
  | receive => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod .receive) _ y).symm
  | corr => exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := ckaStT) _ ckaStOfV (sLay_ckaSt_layEnc _) y).symm

theorem prngSessQueryCode_opCap_okOn {ℓ w capChal B : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (prngChalAnsA_opCap capOp capChal) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := prngTargetIface ℓ Pt) g = true)
      (reSampQC f (prngSessQueryCode_opCap w hw0 capOp capChal)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  refine mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
    prngG_sigma_split (prngWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff (prngWireBij ℓ Pt) capOp _) _ M ⟨fun g₀ => ?_⟩
  intro _ _ _
  exact PrimOKC.mono_time (sessTag_primOKC_at_cap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hcapChal hPt (prng_primAdd_domain ℓ Pt hLawfulPt)
    prngG_sigma_split (prngWireBij ℓ Pt) (A := prngChalAnsA_opCap capOp capChal) M (.inr (.inr g₀))
    (fun _ _ => Iff.rfl) (prngCod_adm g₀) (by cases g₀ <;> rfl)
    (prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀)
    (prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀)
    fun _ y => by
      cases g₀ with
      | process => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .process) _ y).symm
      | challPrng => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrng) _ y).symm
      | challPrf => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .challPrf) _ y).symm
      | corr => exact (sLay_layEnc (ℓ := ℓ) (Pt := Pt) ((prngTargetIface ℓ Pt).cod .corr) _ y).symm)
    (fun _ => Nat.le_add_left _ _)

theorem fsSessQueryCode_opCap_okOn {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fsChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (FsG Pt ℓ) hLawfulPt (lawful_fsG_domain Pt ℓ hLawfulPt))
    fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff (fsaeadHeaderWireBij ℓ Pt) capOp _)
    _ M (fsChalQC_tight_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem f8SessQueryCode_opCap_okOn {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    fig8G_sigma_split (fig8SmWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff (fig8SmWireBij ℓ Pt) capOp _)
    _ M (f8ChalQC_tight35_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem dfSessQueryCode_opCap_okOn {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIfaceDF ℓ Pt) g = true)
      (reSampQC f (dfSessQueryCode_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeOfChal_opCap_okOn hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) (sessAnsPred_opCap_prim_iff (fig8SmDFWireBij ℓ Pt) capOp _)
    _ M (dfChalQC_tight_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem f8SessQueryCodeAll_opCap_ok {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (fig8ChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (f8SessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_ok hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    fig8G_sigma_split (fig8SmWireBij ℓ Pt) _ (sessAnsPred_opCap_prim_iff (fig8SmWireBij ℓ Pt) capOp _)
    _ M (f8ChalQC_tight35_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)

theorem dfSessQueryCodeAll_opCap_ok {ℓ w capNat B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w M (aEnc ℓ Pt) (dfChalAnsA_opCap w capOp capTag capNat) B (fun _ => True)
      (reSampQC f (dfSessQueryCodeAll_opCap w hw0 capOp capTag capNat)) :=
  mkSessQueryCodeAll_opCap_ok hw0 hcapOp hPt
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) _ (sessAnsPred_opCap_prim_iff (fig8SmDFWireBij ℓ Pt) capOp _)
    _ M (dfChalQC_tight_ok_opCap hw0 hcapTag hcapNat hLawfulPt hPt M)


theorem fig8RedGenOK1_cka_opCap {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) (ckaChalAnsA_opCap capOp capChal)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (ckaSessQueryCode_opCap w hw0 capOp capChal)))
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (ckaWireBij ℓ Pt)
    (ckaSessQueryCode_opCap w hw0 capOp capChal) (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (ckaSessQueryCode_opCap_okOn hw0 hcapOp hcapChal hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_prng_opCap {ℓ w capChal : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcapOp : ∀ o, Fits w (capOp o)) (hcapChal : Fits w capChal)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (prngChalAnsA_opCap capOp capChal)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (prngSessQueryCode_opCap w hw0 capOp capChal)))
      (reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (prngWireBij ℓ Pt)
    (prngSessQueryCode_opCap w hw0 capOp capChal) (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (prngSessQueryCode_opCap_okOn hw0 hcapOp hcapChal hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_fs_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fsChalAnsA_opCap w capOp capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_opCap w hw0 capOp capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fsaeadHeaderWireBij ℓ Pt)
    (fsSessQueryCode_opCap w hw0 capOp capTag capNat) (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (fsSessQueryCode_opCap_okOn hw0 hcapOp hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_f8_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fig8ChalAnsA_opCap w capOp capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (f8SessQueryCode_opCap w hw0 capOp capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fig8SmWireBij ℓ Pt)
    (f8SessQueryCode_opCap w hw0 capOp capTag capNat) (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (f8SessQueryCode_opCap_okOn hw0 hcapOp hcapTag hcapNat hLawfulPt hPt RAMMacros.none)

theorem fig8RedGenOK1_df_opCap {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {capOp : SessOp → ℕ} {capTag : SMTagDF → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hcapOp : ∀ o, Fits w (capOp o)) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (dfChalAnsA_opCap w capOp capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (dfSessQueryCode_opCap w hw0 capOp capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R₀))) := by
  intro hw0 f
  exact sessRedGenOK1_of_queryCodeOKOn hw64 hw192 (fig8SmDFWireBij ℓ Pt)
    (dfSessQueryCode_opCap w hw0 capOp capTag capNat) (fun g => sessFlatTag g = true)
    (fig8ToSessOps K decT R₀) (fig8ToSessOps_redOps K decT hOps) (reSamp_liftFig8_queriesIn_flat f R₀)
    (dfSessQueryCode_opCap_okOn hw0 hcapOp hcapTag hcapNat hLawfulPt hPt RAMMacros.none)


end Computational.Proofs.WordRAM.Session.SessOpAnsCap
