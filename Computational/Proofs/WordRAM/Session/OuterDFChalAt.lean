/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import sLayPtDesCodeCap, crPostExpr, fig8CrRawT, fsCapNat, and fig8CapNat appear in per-tag QueryCode signatures
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import mkSessQueryCodeAll appears in all-tag per-tag QueryCode signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap  -- proof-setup: allow-public-import df_gsuppFiniteAll_of_wire_cr and dfDefault_chalAns support per-tag Fig8DFG simulation glue
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Per-Tag Answer Caps (`*_at`) and `bPost = 35` `.cr` Tightening for `OuterDFSlice` (`OuterDFChalAt`)

**Not trusted.** Provides per-tag challenger answer predicates (`fsChalAnsA_at`, `fig8ChalAnsA_at`,
`dfChalAnsA_at`) and per-tag native challenger `QueryCode`s (`fsChalQC_at`, `f8ChalQC_at`,
`dfChalQC_at`, plus `fsSessQueryCode_at`, `f8SessQueryCode_at`, `f8SessQueryCodeAll_at`,
`dfSessQueryCodeAll_at`) at tight `.cr` post-processing multiplier
`bPost w := if w ≤ 192 then 35 else w + 28`:

1. **`bPost` & `queryPrimOKN_post_bPost` (§1)**: tightens `codeQueryNPost` multiplier from `w + 28`
   to `35` on `w ≤ 192` via `compileExpr_ok` (`23 * w + 30 ≤ 128 * 35`).
2. **Per-tag `FsG` kit (§2)**: delegates the `FsG` per-tag `QueryCode` and `AnsPred` kit to
   `Fig8ChallCodecs` plus `fsDefault_chalAns_at`, `fs_gsuppFiniteAll_at`, `fsSessQueryCode_at_queryR`.
3. **Shared `.cr` post-processor & unified `Fig8G`/`Fig8DFG` kits (§3–§5)**: shared `crPostExpr`
   correctness lemmas, generic `smTag_at_primOKC_ne_cr` / `smCr_primOKC_gen`, and per-tag kits for
   `Fig8G` (`SMTag`) and `Fig8DFG` (`SMTagDF`) at `bPost w`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros
  RAMProgram packBits wordsFor writeWords)
open ReductionDsl (BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec Iface Ops PlainT PtT
  SMTag SMTagDF Sig Ty atomicFig8Ops atomicSessionOps atomicSig ckaStOfV ckaStT fig8CtOfV fig8CtT
  fig8SmIface fig8SmIfaceDF fig8StOfV fig8StT fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT
  fsaeadHeaderIface lpubOfV lpubT smRrDec smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK SerFPost)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.Compose (ExprOK.mono_time seq_det)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK blockAt_cast compileExpr
  compileExpr_ok exprExtra exprLen exprReq foldrX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline Repr ValFitsW
  exprFitsW guardRun numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono regC regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_update SafeAll execs loadSlot storeSlot
  straight_spec)
open Computational.Proofs.WordRAM.Compile.QueryG (JSpec.queryThen PrimOKC.mono_time TailPost
  TailPre envHead envHead_cons framePre_head mem_gsupp_query qSeg1 qSeg1_exec qSeg1_length
  qSeg1_safe qSeg4_exec qSeg4_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN codeQueryN codeQueryN_length qSeg3N
  qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK JSpec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (bind_keyC)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain
  lawful_fig8G_domain lawful_fsG_sigma lawful_primAdd_domain)
open Computational.Proofs.WordRAM.Native.DesCost (ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (NSerI SerKeepN nwSerCode nwSerCode_length
  nwSer_serFOK serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sLay_ckaSt_layEnc
  sLay_fig8Ct_layEnc sLay_fsRecvSt_layEnc sLay_fsSendSt_layEnc sLay_lpub_layEnc
  sLay_opt_map_layEnc sLay_smRr_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (encode_boolToParty fig8SmChalSer
  fig8SmChalSer_bits_inr fig8SmDFChalSer fig8SmDFChalSer_bits_inr lawful_wireBij_domCodec
  length_lt_layEncList regQ_ge13)
open Computational.Proofs.WordRAM.RamLib.Instr (queryCfg queryIn queryOK)
open Computational.Proofs.WordRAM.RamLib.Run (obind_pure_some runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
  mkSessQueryCodeOfChal_queryR)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (codeQueryNPost crPostExpr emptyOps
  fig8CapNat fig8ChalAnsA fig8Cod_adm_ne_cr fig8CrRawT fig8CrRawT_adm fig8DFChalAnsA
  fig8DFCod_adm_ne_cr fig8SmAns_layEnc_ne_cr fig8St_layEnc_toCrRaw fsCapNat queryPrimOKN_post_atB
  sLayPtDesCodeCap sLayPtDesLenCap sessTag_primOKC_capNat sharedWF_df_imp_fig8DFChalAnsA
  sharedWF_f8_imp_fig8ChalAnsA smChalCrEntry_atB smCr_primOKC_atB)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed reSampEC
  sessBaseIface sessBaseWireBij sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ChalTargetPrimOK fig8DFG_sigma_split
  fig8G_sigma_split fig8UnliftedOpB fsG_sigma_split mkSessQueryCodeOfChal
  mkSessQueryCodeOfChal_okOn_at pqLenGuardBlk_sessWireAnsA_ok primAddAnsBits reSampQC
  sessBaseExtCodeC sessFlatTag sessPureExtCode sessWireAnsA sessWire_pair_split)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8AnsBack fig8AnsFwd fig8DFAnsBack
  fig8DFToQ fig8SmDFWireBij fig8SmWireBij fig8ToQ fsHdrAnsBack fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fig8AnsCap fig8DFAnsCap fsAnsCap
  sharedWF_df sharedWF_f8 sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (mkSessQueryCodeAll
  queryPrimOKN_core queryTailN_base)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (dfDefault_chalAns
  df_gsuppFiniteAll_of_wire_cr)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (f8Default_chalAns
  f8_gsuppFiniteAll_of_wire_cr fsDefault_chalAns)

namespace Computational.Proofs.WordRAM.Session.OuterDFChalAt

/-! ## §1. Tight `.cr` Post-Processing Multiplier `bPost w` & `queryPrimOKN_post_bPost` -/

section TightPostPrimOKC

/-- Tight `.cr` post-processing multiplier (`35` on `w ≤ 192`, `w + 28` above `192`). -/
@[expose] def bPost (w : ℕ) : ℕ :=
  if w ≤ 192 then 35 else w + 28

theorem bPost_ge_28 (w : ℕ) : 28 ≤ bPost w := by dsimp [bPost]; split_ifs <;> bound_solve

theorem bPost_w_ok (w : ℕ) : 23 * w + 30 ≤ 128 * bPost w := by dsimp [bPost]; split_ifs <;> bound_solve

open Classical in
/-- `PrimOKC` for `codeQueryNPost` at tight multiplier `bPost w` (`35` on `w ≤ 192`). -/
theorem queryPrimOKN_post_bPost {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A A₀ : AnsPred I} {rawT : Ty S} (hw : 0 < w) (g : I.Tag)
    (rawClamp : (I.dom g).denote → (I.cod g).denote → rawT.denote)
    (clamp : (I.dom g).denote → (I.cod g).denote → (I.cod g).denote)
    (ePost : Expr (emptyOps S) [rawT] (I.cod g))
    (heZero : ∀ v, exprExtra (loopBase (emptyOps S)) ePost (.cons v .nil) = 0)
    (hRawFit : ∀ x a, A₀ g x a → ValFitsW w enc rawT (rawClamp x a))
    (hPostFit : ∀ x a, A₀ g x a → exprFitsW w enc ePost (.cons (rawClamp x a) .nil))
    (hPostEval : ∀ x a, A₀ g x a → ePost.eval (.cons (rawClamp x a) .nil) = clamp x a)
    (hA_imp : ∀ x a, A g x a → A₀ g x a ∧ clamp x a = a)
    (hA_clamp : ∀ x a, A₀ g x a → A g x (clamp x a))
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws = packBits w (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) ∧
      n = (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)) = some (⟨g, x⟩, []))
    (hG₀ : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardOK w M A₀ p o lG regQ regC regT tG)
    {In : List Bool → rawT.denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD rawT tD In)
    (hsplitN : ∀ x a, A₀ g x a → ∃ bs, In bs (rawClamp x a) ∧ BitCodec.encode
          (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote) ++ bs)
    (hL : ∀ x a, A₀ g x a → (BitCodec.encode
        (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let E0 := loopBase (emptyOps S)
    let lPost := exprLen E0 ePost
    let rPost := exprReq E0 ePost
    let TPost := bPost w * ePost.cost
    PrimOKC (O := O) w M enc A (codeQueryNPost serC guardC desC (compileExpr w E0 ePost) lS lG lD)
      ((lS + lG + lD + 12) + lPost + 6) (max 3 (rPost + 2))
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12 + TPost + 6) :=
  queryPrimOKN_post_atB (bPost w) (bPost_ge_28 w) (bPost_w_ok w) hw g rawClamp clamp ePost heZero
    hRawFit hPostFit hPostEval hA_imp hA_clamp hlS hlG hlD hKS2 hKD hS hOut hdec hG₀ hD hsplitN
    hL hmG hmD

/-- Build the challenger `QueryCode I` with a per-tag wire-answer bit-length cap `capTag g₀`. -/
abbrev mkNativeChalQueryCodeCap_at {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hadm : ∀ g₀ : I.Tag, adm ℓ Pt (I.cod g₀) = true) (w : ℕ) (hw0 : 0 < w)
    (capTag : I.Tag → ℕ) (capNat : ℕ)
    (chalSer : (g₀ : I.Tag) → NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) : QueryCode I :=
  Fig8ChallCodecs.mkNativeChalQueryCodeCap_at hI hadm w hw0 capTag capNat chalSer

end TightPostPrimOKC

/-! ## §2. Per-Tag `FsG` Challenger Kit (`fsChalAnsA_at`, `fsChalQC_at`, `fsSessQueryCode_at`) -/

section FsPerTag

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]

/-- Native challenger `QueryCode` for `fsaeadHeaderIface` (`FsG Pt ℓ`) with per-tag `capTag`. -/
abbrev fsChalQC_at (w : ℕ) (hw0 : 0 < w)
    (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) : QueryCode (fsaeadHeaderIface ℓ Pt) :=
  Fig8ChallCodecs.fsChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat

section FsSess

variable [DecidableEq Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FsBaseI" =>
  sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)

/-- Per-tag `AnsPred` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)`. -/
abbrev fsChalAnsA_at (w capPrim : ℕ) (capTag : FSAEADTag → ℕ)
    (capNat : ℕ := fsCapNat) : AnsPred FsBaseI :=
  Fig8ChallCodecs.fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w capPrim capTag capNat

/-- Full `QueryCode` on `sessBaseIface … (fsaeadHeaderIface ℓ Pt)` with `capPrim` and `capTag`. -/
abbrev fsSessQueryCode_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : FSAEADTag → ℕ) (capNat : ℕ := fsCapNat) : QueryCode FsBaseI :=
  Fig8ChallCodecs.fsSessQueryCode_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w hw0 capPrim capTag capNat

theorem fsChalAnsA_at_prim {w capPrim capNat : ℕ} (capTag : FSAEADTag → ℕ)
    (g : (FsBaseI).Tag) (x : ((FsBaseI).dom g).denote) (y : ((FsBaseI).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fsaeadHeaderWireBij ℓ Pt) capPrim g x y :=
  Fig8ChallCodecs.fsChalAnsA_at_prim capTag g x y hne

theorem sharedWF_fs_imp_fsChalAnsA_at {w n q capPrim : ℕ} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (hcap : fsAnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) (r : (FsG Pt ℓ).Range (fsHdrToQ ℓ Pt g₀ x))
    (hwf : sharedWF_fs Pt ℓ w n q (fsHdrToQ ℓ Pt g₀ x) r) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fsCapNat (.inr (.inr g₀)) x (fsHdrAnsBack ℓ Pt g₀ x r) :=
  Fig8ChallCodecs.sharedWF_fs_imp_fsChalAnsA_at g₀ hcap x r hwf

theorem fsDefault_chalAns_at {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fsaeadHeaderWireBij ℓ Pt).ansBack g₀ x default) :=
  fsDefault_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem fs_gsuppFiniteAll_at {w capPrim capNat : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    (capTag : FSAEADTag → ℕ) (f : SampFn FsBaseI) :
    GsuppFiniteAll (reSampI FsBaseI f) (fsChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .cs)
      (max (capTag .cr) (max (capTag .dl) (capTag .ij))))))
  intro α oa
  exact gsuppFiniteAll_of_lawfulSigma_sessWireAnsA
    (A := fsChalAnsA_at w capPrim capTag capNat) (cap := capMax) hLawfulPt
    (lawful_fsG_sigma Pt ℓ hLawfulPt) fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) f
    (fun g _ _ hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by bound_solve [capMax])) oa

theorem fsChalQC_at_ok {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat) (fsChalQC_at w hw0 capTag capNat) M :=
  Fig8ChallCodecs.fsChalQC_at_ok hw0 hcapTag hcapNat hLawfulPt hPt M

theorem fsSessQueryCode_at_okOn {w capPrim capNat B : ℕ} {capTag : FSAEADTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI FsBaseI f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (fsChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = true)
      (reSampQC f (fsSessQueryCode_at w hw0 capPrim capTag capNat)) :=
  Fig8ChallCodecs.fsSessQueryCode_at_okOn hw0 hcapPrim hcapTag hcapNat hLawfulPt hPt M

theorem fig8RedGenOK1_fs_at {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcapPrim : Fits w capPrim)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) :
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI FsBaseI f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (fsChalAnsA_at w capPrim capTag capNat)
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC f (sessBaseExtCodeC w hw0 (fsSessQueryCode_at w hw0 capPrim capTag capNat)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))) :=
  Fig8ChallCodecs.fig8RedGenOK1_fs_at hw64 hw192 hcapPrim hcapTag hcapNat hLawfulPt hPt R₀ hOps

theorem fsSessQueryCode_at_queryR {w capPrim capNat C_R : ℕ} (hw0 : 0 < w) (hC : 3 ≤ C_R)
    (capTag : FSAEADTag → ℕ) :
    QueryR C_R (reSampQC
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)
      (fsSessQueryCode_at w hw0 capPrim capTag capNat)) :=
  mkSessQueryCodeOfChal_queryR hw0 hC (fsaeadHeaderWireBij ℓ Pt)
    (fsChalQC_at w hw0 capTag capNat) (fun _ => by change 1 + 2 ≤ C_R; omega)

end FsSess

end FsPerTag

/-! ## §3. Shared SM (`Fig8G` / `Fig8DFG`) Entry Builders -/

/-- Shared non-`.cr` entry builder for `f8ChalQC_at` and `dfChalQC_at`. -/
abbrev smChalNeEntry {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (toQ : (g₀ : I.Tag) → (I.dom g₀).denote → W.Domain) (w : ℕ) (hw0 : 0 < w) (cap capNat : ℕ)
    (g₀ : I.Tag) (hadm : adm ℓ Pt (I.cod g₀) = true)
    (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom g₀) []) :
    Gen × ℕ × ℕ × ((I.dom g₀).denote → ℕ) :=
  Fig8ChallCodecs.smChalNeEntry toQ w hw0 cap capNat g₀ hadm S0

/-- Shared `.cr` entry builder for `f8ChalQC_at` and `dfChalQC_at`. -/
abbrev smChalCrEntry {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (toQ : (g₀ : I.Tag) → (I.dom g₀).denote → W.Domain) (w : ℕ) (hw0 : 0 < w) (cap capNat : ℕ)
    (crTag : I.Tag) (S0 : NSerI w (aEnc ℓ Pt) regQ (I.dom crTag) []) :
    Gen × ℕ × ℕ × ((I.dom crTag).denote → ℕ) :=
  smChalCrEntry_atB toQ w hw0 (bPost w) cap capNat crTag S0

/-! ## §4. Per-Tag `Fig8G` Challenger Kit (`fig8ChalAnsA_at`, `f8ChalQC_at`, `f8SessQueryCode_at`) -/

section Fig8PerTag

section Fig8Code

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]

/-- Native challenger `QueryCode` for `fig8SmIface` (`Fig8G Pt ℓ`) with per-tag `capTag` and
`bPost w` (`35` on `w ≤ 192`) on `.cr`. -/
@[expose] def f8ChalQC_at (w : ℕ) (hw0 : 0 < w)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIface ℓ Pt) :=
  let mkNe (g₀ : SMTag) (hne : g₀ ≠ .cr) :=
    smChalNeEntry (I := fig8SmIface ℓ Pt) (fig8ToQ ℓ Pt) w hw0 (capTag g₀) capNat g₀
      (fig8Cod_adm_ne_cr g₀ hne) (fig8SmChalSer w regQ_ge13 [true] g₀)
  let entry : (g₀ : SMTag) → Gen × ℕ × ℕ × (((fig8SmIface ℓ Pt).dom g₀).denote → ℕ)
    | .tr => mkNe .tr (by decide)
    | .ch => mkNe .ch (by decide)
    | .dl => mkNe .dl (by decide)
    | .ij => mkNe .ij (by decide)
    | .cr => smChalCrEntry (I := fig8SmIface ℓ Pt) (fig8ToQ ℓ Pt) w hw0 (capTag .cr) capNat .cr
        (fig8SmChalSer w regQ_ge13 [true] .cr)
  { gQ := fun g₀ => (entry g₀).1, lQ := fun g₀ => (entry g₀).2.1,
    rQ := fun g₀ => (entry g₀).2.2.1, XQ := fun g₀ => (entry g₀).2.2.2 }

end Fig8Code

section Fig8Sess

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "F8BaseI" =>
  sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)

/-- Per-tag `AnsPred` on `sessBaseIface … (fig8SmIface ℓ Pt)`. -/
@[expose] def fig8ChalAnsA_at (w capPrim : ℕ) (capTag : SMTag → ℕ)
    (capNat : ℕ := fig8CapNat) : AnsPred F8BaseI
  | .inl o, x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      fig8ChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (capTag g₀) capNat (.inr (.inr g₀)) x y

theorem fig8ChalAnsA_at_prim {w capPrim capNat : ℕ} (capTag : SMTag → ℕ)
    (g : (F8BaseI).Tag) (x : ((F8BaseI).dom g).denote) (y : ((F8BaseI).cod g).denote)
    (hne : ∀ g₀, g ≠ .inr (.inr g₀)) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat g x y ↔
      sessWireAnsA (fig8SmWireBij ℓ Pt) capPrim g x y := by
  rcases g with o | (s | g₀)
  · rfl
  · rfl
  · exact absurd rfl (hne g₀)

theorem sharedWF_f8_imp_fig8ChalAnsA_at {w n q capPrim : ℕ} {capTag : SMTag → ℕ}
    (g₀ : SMTag) (hcap : fig8AnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fig8SmIface ℓ Pt).dom g₀).denote) (r : (Fig8G Pt ℓ).Range (fig8ToQ ℓ Pt g₀ x))
    (hwf : sharedWF_f8 Pt ℓ w n q (fig8ToQ ℓ Pt g₀ x) r) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fig8CapNat (.inr (.inr g₀)) x (fig8AnsBack ℓ Pt g₀ x r) :=
  sharedWF_f8_imp_fig8ChalAnsA g₀ hcap x r hwf

theorem f8Default_chalAns_at {w capPrim capNat : ℕ} {capTag : SMTag → ℕ}
    (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : SMTag) (x : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmWireBij ℓ Pt).ansBack g₀ x default) :=
  f8Default_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem f8_gsuppFiniteAll_at {w capPrim capNat : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    (capTag : SMTag → ℕ) (f : SampFn F8BaseI) :
    GsuppFiniteAll (reSampI F8BaseI f) (fig8ChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .dl) (max (capTag .ij) (capTag .cr)))))
  intro α oa
  exact f8_gsuppFiniteAll_of_wire_cr (A := fig8ChalAnsA_at w capPrim capTag capNat)
    (capMax := capMax) hLawfulPt f
    (fun g _ _ hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by bound_solve [capMax]))
    (fun _ _ _ hy ha => hy.2.2.2 _ ha) oa

/-- Flat-tag `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def f8SessQueryCode_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode F8BaseI :=
  mkSessQueryCodeOfChal (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_at w hw0 capTag capNat)

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIface ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def f8SessQueryCodeAll_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode F8BaseI :=
  mkSessQueryCodeAll (fig8SmWireBij ℓ Pt) w hw0 capPrim (f8ChalQC_at w hw0 capTag capNat)

theorem f8ChalQC_at_cr_primOKC {w capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {A : AnsPred F8BaseI}
    (hA : ∀ x a, A (.inr (.inr .cr)) x a ↔
      fig8ChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr .cr)) x a)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI F8BaseI f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    let qc := f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) A
      (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (J_re.dom (.inr (.inr .cr))) (J_re.cod (.inr (.inr .cr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) :=
  smCr_primOKC_atB (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (bPost w) (bPost_ge_28 w) (bPost_w_ok w) (fig8SmWireBij ℓ Pt)
    .cr rfl hw0 hcapTag hcapNat
    (lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt))
    hPt fig8G_sigma_split (fig8SmChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
    (fig8SmChalSer_bits_inr w regQ_ge13 .cr) (fun _ a => fig8St_layEnc_toCrRaw a) hA M

theorem f8ChalQC_at_ok {w capPrim capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (M : RAMMacros) :
    ChalTargetPrimOK (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt)
      (fig8ChalAnsA_at w capPrim capTag capNat) (f8ChalQC_at w hw0 capTag capNat) M where
  chal_ok g₀ := by
    intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
    have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
    by_cases hcr : g₀ = .cr
    · subst hcr
      exact f8ChalQC_at_cr_primOKC (B := B) (A := fig8ChalAnsA_at w capPrim capTag capNat)
        hw0 (hcapTag .cr) hcapNat hLawfulPt hPt (fun _ _ => Iff.rfl) M
    · have hne := PrimOKC.mono_time
        (sessTag_primOKC_capNat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) hw0 (hcapTag g₀) hcapNat hPt hL fig8G_sigma_split
          (fig8SmWireBij ℓ Pt) (A := fig8ChalAnsA_at w capPrim capTag capNat) M (.inr (.inr g₀))
          (fig8Cod_adm_ne_cr g₀ hcr)
          (fun _ _ => by cases g₀ with | cr => exact absurd rfl hcr | _ => exact Iff.rfl)
          (fig8SmChalSer w regQ_ge13 [true] g₀) (fig8SmChalSer_bits_inr w regQ_ge13 g₀)
          (fig8SmAns_layEnc_ne_cr g₀ hcr))
        (fun _ => Nat.le_add_left _ (B * J_re.qCost (.inr (.inr g₀))))
      cases g₀ with
      | cr => exact absurd rfl hcr
      | tr | ch | dl | ij => exact hne

theorem f8SessQueryCode_at_okOn {w capPrim capNat B : ℕ} {capTag : SMTag → ℕ}
    (hw0 : 0 < w) (hcapPrim : Fits w capPrim) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hcapNat : Fits w capNat) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI F8BaseI f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    @QueryCodeOKOn _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) (fig8ChalAnsA_at w capPrim capTag capNat) B
      (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := fig8SmIface ℓ Pt) g = true)
      (reSampQC f (f8SessQueryCode_at w hw0 capPrim capTag capNat)) := by
  intro f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  have hL := lawful_primAdd_domain ℓ Pt (Fig8G Pt ℓ) hLawfulPt (lawful_fig8G_domain Pt ℓ hLawfulPt)
  exact mkSessQueryCodeOfChal_okOn_at hw0 hcapPrim hPt hL fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    (fig8ChalAnsA_at_prim capTag) (f8ChalQC_at w hw0 capTag capNat) M
    (f8ChalQC_at_ok (B := B) hw0 hcapTag hcapNat hLawfulPt hPt M).chal_ok

end Fig8Sess

end Fig8PerTag

/-! ## §5. Per-Tag `Fig8DFG` Challenger Kit (`dfChalAnsA_at`, `dfChalQC_at`, `dfSessQueryCodeAll_at`) -/

section Fig8DFPerTag

section Fig8DFCode

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]

/-- Native challenger `QueryCode` for `fig8SmIfaceDF` (`Fig8DFG Pt ℓ`) with per-tag `capTag` and
`bPost w` (`35` on `w ≤ 192`) on `.cr`. -/
@[expose] def dfChalQC_at (w : ℕ) (hw0 : 0 < w)
    (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode (fig8SmIfaceDF ℓ Pt) :=
  let mkNe (g₀ : SMTagDF) (hne : g₀ ≠ .cr) :=
    smChalNeEntry (I := fig8SmIfaceDF ℓ Pt) (fig8DFToQ ℓ Pt) w hw0 (capTag g₀) capNat g₀
      (fig8DFCod_adm_ne_cr g₀ hne) (fig8SmDFChalSer w regQ_ge13 [true] g₀)
  let entry : (g₀ : SMTagDF) → Gen × ℕ × ℕ × (((fig8SmIfaceDF ℓ Pt).dom g₀).denote → ℕ)
    | .tr => mkNe .tr (by decide)
    | .ch => mkNe .ch (by decide)
    | .dl => mkNe .dl (by decide)
    | .ij => mkNe .ij (by decide)
    | .df => mkNe .df (by decide)
    | .cr => smChalCrEntry (I := fig8SmIfaceDF ℓ Pt) (fig8DFToQ ℓ Pt) w hw0 (capTag .cr) capNat .cr
        (fig8SmDFChalSer w regQ_ge13 [true] .cr)
  { gQ := fun g₀ => (entry g₀).1, lQ := fun g₀ => (entry g₀).2.1,
    rQ := fun g₀ => (entry g₀).2.2.1, XQ := fun g₀ => (entry g₀).2.2.2 }

end Fig8DFCode

section Fig8DFSess

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "DFBaseI" =>
  sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)

/-- Per-tag `AnsPred` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)`. -/
@[expose] def dfChalAnsA_at (w capPrim : ℕ) (capTag : SMTagDF → ℕ)
    (capNat : ℕ := fig8CapNat) : AnsPred DFBaseI
  | .inl o, x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) capPrim (.inl o) x y
  | .inr (.inl s), x, y => sessWireAnsA (fig8SmDFWireBij ℓ Pt) capPrim (.inr (.inl s)) x y
  | .inr (.inr g₀), x, y =>
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w (capTag g₀) capNat (.inr (.inr g₀)) x y

theorem sharedWF_df_imp_dfChalAnsA_at {w n q capPrim : ℕ} {capTag : SMTagDF → ℕ}
    (g₀ : SMTagDF) (hcap : fig8DFAnsCap ℓ q n g₀ ≤ capTag g₀)
    (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) (r : (Fig8DFG Pt ℓ).Range (fig8DFToQ ℓ Pt g₀ x))
    (hwf : sharedWF_df Pt ℓ w n q (fig8DFToQ ℓ Pt g₀ x) r) :
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag fig8CapNat (.inr (.inr g₀)) x (fig8DFAnsBack ℓ Pt g₀ x r) :=
  sharedWF_df_imp_fig8DFChalAnsA g₀ hcap x r hwf

theorem dfDefault_chalAns_at {w capPrim capNat : ℕ} {capTag : SMTagDF → ℕ}
    (hcap : ∀ g₀, 1 ≤ capTag g₀) (g₀ : SMTagDF) (x : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) :
    dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w capPrim capTag capNat (.inr (.inr g₀)) x
      ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x default) :=
  dfDefault_chalAns (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (cap := capTag g₀) (capNat := capNat) (hcap g₀) g₀ x

theorem df_gsuppFiniteAll_at {w capPrim capNat : ℕ} (hLawfulPt : LawfulBitCodec Pt)
    (capTag : SMTagDF → ℕ) (f : SampFn DFBaseI) :
    GsuppFiniteAll (reSampI DFBaseI f) (dfChalAnsA_at w capPrim capTag capNat) := by
  let capMax := max capPrim
    (max (capTag .tr) (max (capTag .ch) (max (capTag .dl)
      (max (capTag .ij) (max (capTag .df) (capTag .cr))))))
  intro α oa
  exact df_gsuppFiniteAll_of_wire_cr (A := dfChalAnsA_at w capPrim capTag capNat)
    (capMax := capMax) hLawfulPt f
    (fun g _ _ hy => by
      rcases g with _ | (_ | g₀)
      · exact le_trans hy (le_max_left _ _)
      · exact le_trans hy (le_max_left _ _)
      · cases g₀ <;> exact le_trans hy.1 (by bound_solve [capMax]))
    (fun _ _ _ hy ha => hy.2.2.2 _ ha) oa

/-- All-tag `QueryCode` on `sessBaseIface … (fig8SmIfaceDF ℓ Pt)` with `capPrim` and `capTag`. -/
@[expose] def dfSessQueryCodeAll_at (w : ℕ) (hw0 : 0 < w) (capPrim : ℕ)
    (capTag : SMTagDF → ℕ) (capNat : ℕ := fig8CapNat) : QueryCode DFBaseI :=
  mkSessQueryCodeAll (fig8SmDFWireBij ℓ Pt) w hw0 capPrim (dfChalQC_at w hw0 capTag capNat)

theorem dfChalQC_at_cr_primOKC {w capNat B : ℕ} {capTag : SMTagDF → ℕ}
    (hw0 : 0 < w) (hcapTag : Fits w (capTag .cr)) (hcapNat : Fits w capNat)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {A : AnsPred DFBaseI}
    (hA : ∀ x a, A (.inr (.inr .cr)) x a ↔
      dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr .cr)) x a)
    (M : RAMMacros) :
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI DFBaseI f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
    let qc := dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat
    @PrimOKC _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re
      BR.domCodec BR.pairCodec w M (aEnc ℓ Pt) A
      (qc.gQ .cr) (qc.lQ .cr) (qc.rQ .cr)
      (J_re.dom (.inr (.inr .cr))) (J_re.cod (.inr (.inr .cr)))
      (fun _ => Comp.query (I := J_re) (.inr (.inr .cr)) (.var .zero))
      (fun x => B * J_re.qCost (.inr (.inr .cr)) + qc.XQ .cr x) :=
  smCr_primOKC_atB (B := B) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (bPost w) (bPost_ge_28 w) (bPost_w_ok w) (fig8SmDFWireBij ℓ Pt)
    .cr rfl hw0 hcapTag hcapNat
    (lawful_primAdd_domain ℓ Pt (Fig8DFG Pt ℓ) hLawfulPt (lawful_fig8DFG_domain Pt ℓ hLawfulPt))
    hPt fig8DFG_sigma_split (fig8SmDFChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
    (fig8SmDFChalSer_bits_inr w regQ_ge13 .cr) (fun _ a => fig8St_layEnc_toCrRaw a) hA M

end Fig8DFSess

theorem crPostExpr_exprReq_le {ℓ cap : ℕ} {Pt : Type} :
    exprReq (loopBase (emptyOps (atomicSig ℓ Pt))) (crPostExpr (ℓ := ℓ) (Pt := Pt) cap) ≤ 28 := by
  bound_solve [crPostExpr, exprReq, loopBase,
    Computational.Proofs.WordRAM.Compile.Templates.ListMap.foldrBReq]

theorem f8ChalQC_at_rQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : SMTag → ℕ) (g₀ : SMTag) :
    (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ ≤ 30 := by
  cases g₀ with
  | tr | ch | dl | ij => bound_solve [f8ChalQC_at]
  | cr => have := crPostExpr_exprReq_le (ℓ := ℓ) (Pt := Pt) (cap := capTag .cr); bound_solve [f8ChalQC_at]

theorem dfChalQC_at_rQ_le {ℓ w capNat : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (capTag : SMTagDF → ℕ) (g₀ : SMTagDF) :
    (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).rQ g₀ ≤ 30 := by
  cases g₀ with
  | tr | ch | dl | ij | df => bound_solve [dfChalQC_at]
  | cr => have := crPostExpr_exprReq_le (ℓ := ℓ) (Pt := Pt) (cap := capTag .cr); bound_solve [dfChalQC_at]

end Fig8DFPerTag

end Computational.Proofs.WordRAM.Session.OuterDFChalAt
