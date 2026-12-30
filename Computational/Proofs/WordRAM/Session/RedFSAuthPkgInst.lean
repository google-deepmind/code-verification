/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr  -- proof-setup: allow-public-import FsAuthReach, FsAuthQPre, FsAuthQPost, FsAuthBext, and RedFSAuthInitTrCr theorems appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOK  -- proof-setup: allow-public-import RouterBoundedInv, routerQueryMacroBudgetOfKd, and FsMultiRouterBudget appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSOKBase
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg, SessAdvUnliftSimHoles, and fig8RedParamsInst appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `#47 redFSAuth` Concrete Router & Budget Instantiation (`Session/RedFSAuthPkgInst`, C7B-FS)

**Not trusted.** Instantiates `RouterQuerySessOK` (`routerQueryCert_of_hooks_kd` +
`aeadKDecExpr_joint_sessOK` + `baseSampBounds_sessDynKit`) and concrete operator, word-width,
and dynamic cost budgets (`fig8XI`, `fig8XS`, `fig8XF`) for **`#47 redFSAuth`**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped vecU8)
open CryptoVerification.E2E.RAM (FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV128 BV256 Comp Env Expr IdKey Iface Ops PK PlainT PtT Sig Ty U32 U8 Var
  atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig atomicSymOps derivedMsgKeysT
  fig8HdrT fig8PubAdT fig8SmCodec fsRecvStT fsRrT fsSendStT fsaeadHeaderIface lctT lpubT slotAdT
  wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length encode_sum_inl
  encode_sum_inr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (liftFsExpr toFsTag)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsQC_dl_XQ_le fsQC_ij_XQ_le)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fig8XF fig8XI fig8XS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.AutoSessRestRedFs (FsAnsPred FsSiteD)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthInitTrCr (FsAuthBext FsAuthHandleGoal
  FsAuthQPost FsAuthQPre FsAuthWd fsAuth_wd_cs_le fsAuth_wd_tr_le redFSAuthBInit
  redFSAuthBInit_le_fig8XI redFSAuthBcSend redFSAuthBfsSend redFSAuthBroot redFSAuthBstart
  redFSAuthTrLocalB redFSAuth_hTrCr_of_router redFSAuth_init_substSrcOK)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert redFSAuth_pkg26_of_core)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (encode_nat_length_le_of_lt_pow
  encode_opt_lct_length_eq encode_option_length_le encode_option_some_length)
open Computational.Proofs.WordRAM.Session.RedFSAuthReach (LocalRouterIn LocalRouterOut fsAuthCapIn
  fsAuthCapK redFSAuth4ArmCert_of_arms)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget RouterHooks
  RouterStInv caps_ofCaps fits_maxWNat lpubShp maxWNat ofCaps_le slotAdShp wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOK (AeadKDecSessOK RouterBoundedInv
  RouterIn RouterOut aeadKDecExpr_joint_sessOK aeadKDecParseBudget aeadRDecOfKdBudget
  aeadREncBudget baseSampBounds_sessDynKit chainFromBudget decIdxSlotOfKdBudget
  encIdxRealBudget encIdxSlotBudget genUpToBudget lPubZeroBudget prgGenOpBudget
  realDlStepOfKdBudget realIjStepOfKdBudget realTrStepBudget receiveRealOfKdBudget
  receiveSlotOfKdBudget routerQueryCert_conseq routerQueryCert_of_hooks_kd
  routerQueryLocalBudgetOfKd routerQueryMacroBudgetOfKd sampleIdealBudget senderKeyBudget
  slotDlStepOfKdBudget slotIjStepOfKdBudget slotKeyBudget slotOtccaAsymBudget
  slotOtccaOfKdBudget slotSaltDecOfKdBudget slotSaltEncBudget slotTrStepBudget)
open Computational.Proofs.WordRAM.Session.RouterSOKBase (aeadKDecParseBudget_fs_le
  aeadKDecSomeWork_fs_le aeadKEnc_fs_le aeadRDecOfKdBudget_fs_le aeadREncBudget_fs_le
  eqPlain_fs_le eqSalt_fs_le eqSlotAd_fs_le eqWireSaltCt_anyCtx_fs_le genUpToBudget_fs_le
  inTransit_fs_le lPubZeroBudget_fs_le prgGenOpBudget_fs_le routerHooks_fs_sound_core
  sampleIdealBudget_fs_le slotKeyBudget_fs_le)

/-! ## §1. Tight Router Operator Weights (`fsPureOpW`, `fsRouterOpW`) & `RouterHooks.Sound` -/

/-- Tight shape-indexed pure-op cost bound on `AtomicPureOp`. -/
def fsPureOpW (ℓ w : ℕ) (Pt : Type) :
    (p : ReductionDsl.AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom p) → ℕ :=
  RouterSOKBase.fsPureOpW ℓ w Pt

/-- Tight shape-indexed operator cost bound on `atomicFig8Ops` against `fsQC` (`sessOpAnsCap ℓ`). -/
def fsRouterOpW (ℓ w : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} :
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ :=
  RouterSOKBase.fsRouterOpW ℓ w Pt

section RouterSound

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FsBI" =>
  sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
local notation "FsReI(" h ")" =>
  reSampI FsBI (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w h)
local notation "OPW" =>
  fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
local notation "FSQC(" h ")" =>
  fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w h n q

private theorem routerHooks_fsAuth_sound {capQ : ℕ} (hWin : RAMWordWindow w)
    (hPQ : fig8PrimCap ℓ ≤ capQ) (hQfit : Fits w capQ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (FsReI(pos_of_ramWordWindow hWin))
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)) :
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) capQ (maxWNat w) OPW).Sound
      (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) (aEnc ℓ Pt)
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin (FSQC(pos_of_ramWordWindow hWin))).W :=
  routerHooks_fs_sound_core hWin.1 hWin.2 hPQ hQfit hPt hfin

end RouterSound

/-! ## §2. Word-Width Budget `fsMultiRouterBudget_of_ramWidthOK` -/

private theorem fsMultiRouterBudget_of_ramWidthOK {ℓ w n qep q qep' : ℕ} {tL : Option ℕ} {t j : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5) (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q) ℓ qR sIdx ∧
    FsMultiRouterBudget w (fsAuthCapIn ℓ n) (2 * q) ℓ qR sIdx ∧
    FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q) ℓ qR sIdx := by
  intro sIdx qR
  have hw64 := hWin.1; have hw192 := hWin.2
  have hHead := sessionRAMTimeMax_fits_headroom64 hw64 hW; clear hW
  have htLt : t < qep' + 2 := (Finset.mem_Ico.mp ht).2
  have hBIn72 : FsMultiRouterBudget w (fsAuthCapIn ℓ n + 72) (2 * q) ℓ qR sIdx := by
    refine ⟨hw64, by dsimp only [fsAuthCapIn]; omega, ?_, ?_, ?_⟩
    · have hCapBound : fsAuthCapIn ℓ n + 72 ≤ 2 * n + 44388680 := by
        dsimp only [fsAuthCapIn]; have : (2 : ℕ) ^ 23 = 8388608 := (by norm_num); omega
      have hTerm1 :
          4 * (768 * (fsAuthCapIn ℓ n + 72 + ℓ) +
            16 * w * (8 * (fsAuthCapIn ℓ n + 72) + ℓ + 4096)) ≤
          (6144 + 1024 * w) * n + 4600000000000 := by nlinarith
      have hNPart : (6144 + 1024 * w) * n ≤ 2048 * (w + 1) * (q + 3) * (n + 1) :=
        (Nat.mul_le_mul_right n (by nlinarith [Nat.le_add_left 3 q])).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ n))
      have hCPart : 4600000000000 ≤ 2 ^ 50 * (q + 2) :=
        le_trans (by norm_num : 4600000000000 ≤ 2 ^ 50 * 2) (Nat.mul_le_mul_left _ (by omega))
      exact lt_of_le_of_lt (hTerm1.trans (by omega)) hHead
    · have hmf : maxForwardJumps = 25000 := rfl
      have hqRLe : qR ≤ q + 2 := Nat.min_le_right _ _
      have hLin : 4 * ((2 * q + 1) * (maxForwardJumps + 1) + 2 * qR + 8) ≤ 200100 * (q + 2) := by
        rw [hmf]; omega
      exact lt_of_le_of_lt
        (hLin.trans (Nat.mul_le_mul_right _ (by norm_num : 200100 ≤ 2 ^ 50)))
        (lt_of_le_of_lt (by omega) hHead)
    · unfold Fits
      have htSub : t - healEpoch tL ≤ q + 7 := by omega
      have hsLe : sIdx ≤ 8 * (q + 2) ^ 2 := by dsimp only [sIdx]; nlinarith
      exact lt_of_le_of_lt
        (hsLe.trans (Nat.mul_le_mul_right _ (by norm_num : 8 ≤ 2 ^ 48)))
        (lt_of_le_of_lt (by omega) hHead)
  have hBIn : FsMultiRouterBudget w (fsAuthCapIn ℓ n) (2 * q) ℓ qR sIdx :=
    RouterQuerySessOK.FsMultiRouterBudget.mono_K
      (by dsimp only [fsAuthCapIn]; omega) (Nat.le_add_right _ 72) hBIn72
  have hBK : FsMultiRouterBudget w (fsAuthCapK ℓ) (2 * q) ℓ qR sIdx :=
    RouterQuerySessOK.FsMultiRouterBudget.mono_K
      (by dsimp only [fsAuthCapK]; omega) (by dsimp only [fsAuthCapK, fsAuthCapIn]; omega) hBIn
  exact ⟨hBK, hBIn, hBIn72⟩

/-! ## §3. Joint `AeadKDecSessOK`, `.dl`/`.ij` `Wd.q` Helpers, & `routerQueryCert_fsAuth` -/

/-- Tight joint-conservation `Bsome` bound for `aeadKDecSomeWork` at `capQ = fsAuthCapIn ℓ n + 72`. -/
@[expose] def fsAuthBsome (ℓ n : ℕ) : ℕ :=
  RouterSOKBase.fsAuthBsome ℓ n

/-- Concrete per-tag router dynamic budget `qB` for `#47 redFSAuth`. -/
@[expose] def fsAuthRouterQBudget (ℓ w n q qR : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) : FSHdrTag → ℕ :=
  let capK := fsAuthCapK ℓ
  let capIn := fsAuthCapIn ℓ n
  let capQ := max capK (capIn + 72)
  let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
  let Bkd := aeadKDecParseBudget w capK capQ opW + fsAuthBsome ℓ n
  routerQueryMacroBudgetOfKd (idOf := idOf) (w := w) (FsAuthBext ℓ w n q)
    capK capIn (2 * q) qR 6 6 6 Bkd opW

private theorem fsAuth_wd_dlIj_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (isIj : Bool)
    (x2 : (fig8HdrT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hhdr : x2.1.1 < 2 ^ 192) (hlv : x2.2.1 < 2 ^ 192)
    (hser : 9 * x2.2.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n) :
    (match isIj with
    | false => (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .dl)) x2 ≤
        FsAuthBext ℓ w n q .dl
    | true => (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .ij)) x2 ≤
        FsAuthBext ℓ w n q .ij : Prop) := by
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  rcases x2 with ⟨⟨ep, t?⟩, lv⟩
  dsimp only [] at hhdr hlv hser
  have hH1 := encode_nat_length_le_of_lt_pow hhdr
  have hH2 := encode_option_length_le t? fun p _ => hPt p
  have hli := encode_nat_length_le_of_lt_pow hlv
  have hlct := encode_opt_lct_length_eq lv; rw [encode_option_some_length] at hlct
  cases isIj
  · have h := fsQC_dl_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl ((ep, t?), lv)) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ fsAuthCapIn ℓ n + 2000 := by
      dsimp only [fsHdrToQ]
      rw [encode_sum_inr, List.length_cons, encode_sum_inl, List.length_cons,
        encode_sum_inr, List.length_cons, encode_prod_length, encode_prod_length]; linarith
    dsimp only [FsAuthWd, FsAuthBext, fsAuthCapIn] at hlen ⊢; exact h.trans (by linarith)
  · have h := fsQC_ij_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 n q ((ep, t?), lv)
    have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij ((ep, t?), lv)) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ fsAuthCapIn ℓ n + 2000 := by
      dsimp only [fsHdrToQ]
      rw [encode_sum_inr, List.length_cons, encode_sum_inr, List.length_cons,
        encode_prod_length, encode_prod_length]; linarith
    dsimp only [FsAuthWd, FsAuthBext, fsAuthCapIn] at hlen ⊢; exact h.trans (by linarith)

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.dl x2` (`≤ FsAuthBext ℓ w n q .dl`). -/
theorem fsAuth_wd_dl_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote)
    (hhdr : x2.1.1 < 2 ^ 192) (hlv : x2.2.1 < 2 ^ 192)
    (hser : 9 * x2.2.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n) :
    (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .dl)) x2 ≤
      FsAuthBext ℓ w n q .dl :=
  fsAuth_wd_dlIj_le hWin hLawfulPt hPt C K Dh encPt encT decT lam false x2 hhdr hlv hser

/-- Concrete `Wd.q` bound on `(sessDynKit … fsQC).W` for `.ij x2` (`≤ FsAuthBext ℓ w n q .ij`). -/
theorem fsAuth_wd_ij_le {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x2 : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote)
    (hhdr : x2.1.1 < 2 ^ 192) (hlv : x2.2.1 < 2 ^ 192)
    (hser : 9 * x2.2.2.1.1.length + 1 ≤ fsAuthCapIn ℓ n) :
    (FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam).q (.inr (.inr .ij)) x2 ≤
      FsAuthBext ℓ w n q .ij :=
  fsAuth_wd_dlIj_le hWin hLawfulPt hPt C K Dh encPt encT decT lam true x2 hhdr hlv hser

/-- `RInv` entry bridge (`RouterStInv` → `RouterBoundedInv`). -/
theorem fsAuth_rInv_of {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ u ≤ 2 * q, ∀ r, RouterStInv (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) u (maxWNat w) r →
      RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q) u r :=
  fun _ hu _ hr => ⟨by omega, hr⟩

/-- `RInv` exit bridge (`RouterBoundedInv` → `RouterStInv`). -/
theorem fsAuth_rInv_to {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] :
    ∀ u ≤ 2 * q, ∀ r, RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q) u r →
      RouterStInv (ℓ := ℓ) (Pt := Pt) (fsAuthCapK ℓ) u (maxWNat w) r :=
  fun _ _ _ hr => hr.2

private theorem routerQueryCert_conseq_caps
    {ℓ w q qR sIdx capK capIn : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : FsAnsPred ℓ w Pt C K Dh encPt encT decT lam hw0}
    {Wd : FsSiteD ℓ w Pt C K Dh encPt encT decT lam hw0} {stage la : Bool}
    {FwdPre : (g : FSHdrTag) → ℕ → ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ} (hKFit : Fits w capK) (hIn72Fit : Fits w (capIn + 72))
    (hNat4 : Fits w (4 * ((2 * q + 1) * (maxForwardJumps + 1) + 2 * qR + 8)))
    (hAnsVal : ∀ g x2 y1, Ans (.inr (.inr (toFsTag g))) x2 y1 →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1)
    (hBase : RouterQueryCert (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idOf hw0 Ans Wd stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK (2 * q))
      (RouterIn (ℓ := ℓ) (Pt := Pt) (w := w) FwdPre capK capIn (2 * q) sIdx)
      (RouterOut (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (encT := encT)
        (fun g _ x2 y1 => Ans (.inr (.inr (toFsTag g))) x2 y1) capK capIn sIdx) qB) :
    RouterQueryCert (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) idOf hw0 Ans Wd stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) capK (2 * q))
      (fun g u x => u < 2 * q ∧ (x.1 = sIdx → FwdPre g u x.2) ∧
        (x.1 ≠ sIdx → LocalRouterIn capK capIn (maxWNat w) g x.2))
      (fun g u x y1 =>
        ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) y1 ∧
        ((x.1 = sIdx ∧ Ans (.inr (.inr (toFsTag g))) x.2 y1) ∨
         (x.1 ≠ sIdx ∧ LocalRouterOut C encT capK capIn (maxWNat w) u g x.2 y1))) qB := by
  have hMaxFit : Fits w (maxWNat w) := fits_maxWNat hw0
  have hNat4' : 4 * ((2 * q + 1) * (maxForwardJumps + 1) + 2 * qR + 8) < 2 ^ w := hNat4
  refine routerQueryCert_conseq hBase (fun g u x hp => ?_) (fun g u x y1 hp hq => ?_) (fun _ => le_rfl)
  · dsimp only [RouterIn]; refine ⟨Nat.le_of_lt hp.1, ?_⟩
    split_ifs with hx
    · exact hp.2.1 hx
    · have hloc := hp.2.2 hx
      cases g with
      | tr => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2⟩
      | ch => exact ⟨⟨hloc.1, hloc.2.1⟩, hloc.2.2.1, hloc.2.2.2.2⟩
      | cs | cr => exact trivial
      | dl | ij =>
        exact ⟨sat_mono (aEnc ℓ Pt) fig8HdrT _ _ x.2.1
          (ofCaps_le (Nat.le_max_left _ _) le_rfl le_rfl fig8HdrT) hloc.1, hloc.2⟩
  · dsimp only [RouterOut] at hq
    split_ifs at hq with hx
    · exact ⟨hAnsVal g x.2 y1 hq, Or.inl ⟨hx, hq⟩⟩
    · have hu : u < 2 * q := hp.1
      have hu1Fit : Fits w (u + 1) := by
        have : u + 1 ≤ (2 * q + 1) * (maxForwardJumps + 1) :=
          (Nat.add_le_add_right (Nat.le_of_lt hu) 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        show u + 1 < 2 ^ w; omega
      have hLimFit : Fits w ((u + 1) * (maxForwardJumps + 1)) := by
        have : (u + 1) * (maxForwardJumps + 1) ≤ (2 * q + 1) * (maxForwardJumps + 1) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt hu) 1)
        show (u + 1) * (maxForwardJumps + 1) < 2 ^ w; omega
      cases g with
      | tr | ch =>
        exact ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w (.opt lctT) (u + 1, wireSaltCtShp capK) y1
          ⟨hu1Fit, caps_ofCaps hKFit (Nat.two_pow_pos w) (Nat.two_pow_pos w) wireSaltCtT⟩ hq, Or.inr ⟨hx, hq⟩⟩
      | cs =>
        exact ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w (.opt fsSendStT)
          ((capK + 2, capK), maxWNat w) y1 ⟨hKFit, hMaxFit⟩ hq, Or.inr ⟨hx, hq⟩⟩
      | cr => exact ⟨by rw [hq]; trivial, Or.inr ⟨hx, hq⟩⟩
      | dl | ij =>
        exact ⟨valFitsW_of_sat (enc := aEnc ℓ Pt) w (.opt (fsRrT (.prod lpubT PlainT)))
          ((), ((u + 1) * (maxForwardJumps + 1), (lpubShp (capIn + 72), (capK + 2, capK)))) y1
          ⟨trivial, ⟨hLimFit, ⟨caps_ofCaps hIn72Fit (Nat.two_pow_pos w) (Nat.two_pow_pos w) lpubT, hKFit⟩⟩⟩ hq.1,
          Or.inr ⟨hx, ⟨hq.1, hq.2.2⟩⟩⟩

/-- **Concrete `RouterQueryCert` for `#47 redFSAuth`**. -/
theorem routerQueryCert_fsAuth {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let Wd := FsAuthWd ℓ n q hWin hLawfulPt C K Dh encPt encT decT lam
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    RouterQueryCert (idsOf idA idB) hw0 Ans Wd stage la sIdx qR
      (RouterBoundedInv (ℓ := ℓ) (Pt := Pt) (w := w) (fsAuthCapK ℓ) (2 * q))
      (FsAuthQPre (n := n) (q := q) Wd sIdx)
      (FsAuthQPost (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (w := w) (n := n) (q := q) sIdx)
      (fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        ℓ w n q qR Pt (idsOf idA idB)) := by
  intro hw0 Ans Wd sIdx qR
  have hfin : GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans :=
    fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
  let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  obtain ⟨hBK, hBIn, hBIn72⟩ := fsMultiRouterBudget_of_ramWidthOK hWin hℓ hW hqep' ht hj
  let idOf := idsOf idA idB
  let opW := fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt
  have hHK := routerHooks_fsAuth_sound (n := n) (q := q) hWin
    (by dsimp only [fig8PrimCap, fsAuthCapK]; omega) hBK.fits_cap hPt hfin
  have hHIn := routerHooks_fsAuth_sound (n := n) (q := q) hWin
    (by dsimp only [fig8PrimCap, fsAuthCapIn]; omega) hBIn.fits_cap hPt hfin
  have hHIn72 := routerHooks_fsAuth_sound (n := n) (q := q) hWin
    (by dsimp only [fig8PrimCap, fsAuthCapIn]; omega) hBIn72.fits_cap hPt hfin
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; omega)
  have hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Ans Wd (fsAuthCapK ℓ)
      (max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72))
      (aeadKDecParseBudget w (fsAuthCapK ℓ) (max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)) opW +
        fsAuthBsome ℓ n) := by
    rw [hCapMax]
    exact aeadKDecExpr_joint_sessOK hBK hBIn72 opW hHIn72 (aeadKDecSomeWork_fs_le idOf hWin.1)
  have hBase := routerQueryCert_of_hooks_kd
    (FwdPre := fun g _ x2 => Wd.q (.inr (.inr (toFsTag g))) x2 ≤ FsAuthBext ℓ w n q g)
    (FwdPost := fun g _ x2 y1 => fsCertAns C K Dh encPt encT decT lam w n q (.inr (.inr (toFsTag g))) x2 y1)
    (BqFwd := FsAuthBext ℓ w n q) stage la (by dsimp only [fsAuthCapIn]; omega) hBK hBIn72 opW
    hHK hHIn hHIn72 (baseSampBounds_sessDynKit hWin.1 hWin.2 RAMMacros.none hfin qc) hKd
    (fun _ _ _ hp _ => hp) (fun _ _ _ _ _ _ hy => ⟨hy.2.1, hy⟩)
  exact routerQueryCert_conseq_caps hBK.fits_cap hBIn72.fits_cap hBK.2.2.2.1 (fun _ _ _ hy => hy.2.1) hBase

/-! ## §4. Concrete Per-Tag Router Budgets & `fig8XS` Closures -/

section BudgetLemmas

variable {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "OPW" =>
  RouterSOKBase.fsRouterOpW (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) ℓ w Pt

private theorem min_capK_div_w_le {n : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    min (fsAuthCapK ℓ / 9) ((fsAuthCapIn ℓ n + 72) / 9) / w ≤ 80000 :=
  ((Nat.div_le_div_right (Nat.min_le_left _ _)).trans
    ((Nat.div_le_div_left hw64 (by decide)).trans_eq
      (Nat.div_div_eq_div_mul (fsAuthCapK ℓ) 9 64))).trans
    (by dsimp only [fsAuthCapK]; exact Nat.div_le_of_le_mul (by linarith))

private theorem fsAuthRouterQBudget_cs_le [BitCodec Pt] [SampleableType Pt] (n q qR : ℕ)
    (idOf : Party → IdentityKey) (hw192 : w ≤ 192) (hqR : qR ≤ q + 2) :
    fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .cs ≤ 60000000 * (q + 2) := by
  have hPrg := prgGenOpBudget_fs_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  dsimp only [fsAuthRouterQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
    routerQueryLocalBudgetOfKd, senderKeyBudget, chainFromBudget, FsAuthBext] at hPrg ⊢
  have hMul : (2 * qR + 4) * prgGenOpBudget (w := w) (fsAuthCapK ℓ) OPW ≤ (4 * (q + 2)) * 12000000 :=
    Nat.mul_le_mul (by linarith) hPrg
  simp only [max_self]; exact max_le (by linarith) (by linarith)

private theorem fsAuthRouterQBudget_tr_le [BitCodec Pt] [SampleableType Pt] (n q qR : ℕ)
    (idOf : Party → IdentityKey) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf .tr ≤ 500000 * ℓ + 3000000000000 * (q + 2) := by
  have hGen := genUpToBudget_fs_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hKE := aeadKEnc_fs_le (ℓ := ℓ) (w := w)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have hRE := aeadREncBudget_fs_le (ℓ := ℓ) (w := w)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf
  have hIdeal := sampleIdealBudget_fs_le (ℓ := ℓ) (w := w)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ
  have hKeyEnc := slotKeyBudget_fs_le (ℓ := ℓ) (w := w) (q := q) (uMax := 2 * q) (qR := qR)
    (capK := fsAuthCapK ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) idOf (by omega)
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain)])
    (.cons (slotAdShp (fsAuthCapK ℓ) (maxWNat w), (fsAuthCapK ℓ + 2, fsAuthCapK ℓ)) .nil)
  have hBext : FsAuthBext ℓ w n q .tr ≤ 6756 * ℓ + 4300000000 := by dsimp only [FsAuthBext]; linarith
  have hSlotEnc : slotSaltEncBudget (idOf := idOf) (w := w) (fsAuthCapK ℓ) (2 * q) qR 6 6 OPW ≤
      270000 * ℓ + 2000000 * (q + 2) + 5700000000 := by
    dsimp only [slotSaltEncBudget] at hKE hKeyEnc ⊢; linarith
  dsimp only [fsAuthRouterQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
    routerQueryLocalBudgetOfKd, realTrStepBudget, slotTrStepBudget, encIdxRealBudget,
    encIdxSlotBudget, slotOtccaAsymBudget, slotOtccaOfKdBudget] at hRE hIdeal hGen hSlotEnc ⊢
  exact max_le (hBext.trans (by linarith)) (max_le (by linarith) (by linarith))

private theorem fsAuthRouterQBudget_dlIj_core [BitCodec Pt] [SampleableType Pt] {n q qR : ℕ}
    (idOf : Party → IdentityKey) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (isIj : Bool) :
    fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf (if isIj then .ij else .dl) ≤
      540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 := by
  have hw64 := hWin.1; have hw192 := hWin.2
  have hminK := min_capK_div_w_le (n := n) hw64 hℓ
  have hCapMax : max (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) = fsAuthCapIn ℓ n + 72 :=
    Nat.max_eq_right (by dsimp only [fsAuthCapK, fsAuthCapIn]; linarith)
  have hGen := genUpToBudget_fs_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hPub : lPubZeroBudget (w := w) (fsAuthCapIn ℓ n) OPW ≤ 58 * n + 1100 * ℓ + 241000000 := by
    refine (lPubZeroBudget_fs_le (ℓ := ℓ) (w := w)
      (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fsAuthCapIn ℓ n)).trans ?_
    dsimp only [fsAuthCapIn]; have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23) 288
    have := Nat.div_mul_le_self ℓ 32; linarith
  have hParse : aeadKDecParseBudget w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) OPW ≤
      58 * n + 1100 * ℓ + 241000000 := by
    refine (aeadKDecParseBudget_fs_le (ℓ := ℓ) (w := w) (capK := fsAuthCapK ℓ) (capQ := fsAuthCapIn ℓ n + 72)
      (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)).trans ?_
    dsimp only [fsAuthCapIn]; have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23 + 72) 288
    have := Nat.div_mul_le_self ℓ 32; linarith
  let Bkd := aeadKDecParseBudget w (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) OPW + RouterSOKBase.fsAuthBsome ℓ n
  have hRDec := aeadRDecOfKdBudget_fs_le (ℓ := ℓ) (w := w) (capQ := fsAuthCapIn ℓ n + 72) (Bkd := Bkd)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hKeyDec := slotKeyBudget_fs_le (ℓ := ℓ) (w := w) (q := q) (uMax := 2 * q) (qR := qR)
    (capK := fsAuthCapK ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) idOf (by omega)
    (Γ := [.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)])
    (.cons (slotAdShp (fsAuthCapIn ℓ n + 72) (maxWNat w), wireSaltCtShp (fsAuthCapIn ℓ n + 72)) .nil)
  have hBeqA := eqSlotAd_fs_le (ℓ := ℓ) (w := w)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hminK
  have hBeqC := (eqWireSaltCt_anyCtx_fs_le (ℓ := ℓ) (w := w)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hminK .nil).trans
    (by omega : 140000000 ≤ 150000000)
  have hEqPl := eqPlain_fs_le (ℓ := ℓ) (w := w) (cap := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hBeqS := eqSalt_fs_le (ℓ := ℓ) (w := w) (cap := fsAuthCapK ℓ)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hBsome : RouterSOKBase.fsAuthBsome ℓ n ≤ 415 * n + 62000 * ℓ + 1800000000 := by
    dsimp only [RouterSOKBase.fsAuthBsome, fsAuthCapIn]
    have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23 + 72) 288
    have := Nat.div_mul_le_self (2 * n + 36 * ℓ + 2 ^ 23 + 72 + 74) 576; linarith
  have hSlotOt : slotOtccaOfKdBudget (idOf := idOf) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72)
      (2 * q) qR 6 6 Bkd OPW .dec ≤ 475 * n + 64000 * ℓ + 3000000 * (q + 2) + 2500000000 := by
    dsimp only [slotOtccaOfKdBudget, slotSaltDecOfKdBudget, Bkd] at hBeqS hBeqA hBeqC hKeyDec hParse ⊢
    linarith
  have hRcvMax : max
      (slotOtccaOfKdBudget (idOf := idOf) (w := w) (fsAuthCapK ℓ) (fsAuthCapIn ℓ n + 72) (2 * q) qR 6 6 Bkd OPW .dec)
      (aeadRDecOfKdBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (w := w)
        (fsAuthCapIn ℓ n + 72) Bkd OPW) ≤
      475 * n + 64000 * ℓ + 3000000 * (q + 2) + 2500000000 :=
    max_le hSlotOt (by dsimp only [Bkd] at hRDec ⊢; linarith)
  obtain ⟨hFind, hAny⟩ := inTransit_fs_le (ℓ := ℓ) (w := w) (q := q) (uMax := 2 * q) (qR := qR)
    (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf (by omega) hminK
  have hBext : FsAuthBext ℓ w n q (if isIj then .ij else .dl) ≤ 400 * n + 10000 * ℓ + 4300000000 := by
    cases isIj <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [FsAuthBext]; linarith)
  cases isIj <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hBext ⊢
    dsimp only [fsAuthRouterQBudget, fsRouterOpW, fsAuthBsome, routerQueryMacroBudgetOfKd,
      routerQueryLocalBudgetOfKd]
    rw [hCapMax]
    dsimp only [realDlStepOfKdBudget, slotDlStepOfKdBudget, realIjStepOfKdBudget, slotIjStepOfKdBudget,
      receiveRealOfKdBudget, receiveSlotOfKdBudget, decIdxSlotOfKdBudget, Bkd] at hPub hParse hRDec hFind hAny hEqPl hGen hRcvMax ⊢
    exact max_le (hBext.trans (by linarith)) (max_le (by linarith) (by linarith)))

private theorem redFSAuthTrLocalB_le (hw192 : w ≤ 192) {q : ℕ} :
    redFSAuthTrLocalB ℓ w q ≤ 280000 * ℓ + 1000000000 * (q + 2) := by
  have hPtEq : 3002 * 1024 + w + 162000 ≤ 3300000 := by linarith
  have hEqMul : (q + 1) * (3002 * 1024 + w + 162000) ≤ (q + 1) * 3300000 := Nat.mul_le_mul_left _ hPtEq
  have hBcSend : redFSAuthBcSend w ≤ 10000000 := max_le (by linarith) (by linarith)
  have hBroot : redFSAuthBroot w q ≤ 23500000 + (q + 1) * 3300000 := by
    unfold redFSAuthBroot
    have hMax : max ((149 * 1024 + w + 2000) + 6 + ((3002 * 1024 + w + 112000) +
        (3002 * 1024 + w + 38000))) ((q + 1) * (3002 * 1024 + w + 162000) + 6) ≤
        7000000 + (q + 1) * 3300000 := max_le (by linarith) (by linarith)
    linarith
  have hBstart : redFSAuthBstart w q + 65000 ≤ 200000000 * (q + 2) := by
    unfold redFSAuthBstart
    have h28 : 28 * (q + 1) * (3002 * 1024 + w + 162000) ≤ 28 * ((q + 1) * 3300000) := by
      rw [Nat.mul_assoc 28 (q + 1)]; exact Nat.mul_le_mul_left 28 hEqMul
    linarith
  have hBfsSend : redFSAuthBfsSend ℓ w ≤ 140000 * ℓ + 400000000 := by
    unfold redFSAuthBfsSend; dsimp only
    have hDiv9 : (18 * ℓ + 2 ^ 14) / 9 ≤ 2 * ℓ + 2000 := Nat.div_le_of_le_mul (by linarith)
    have hDiv32 : ((18 * ℓ + 2 ^ 14) / 9) / 32 ≤ 2 * ℓ + 2000 := (Nat.div_le_self _ 32).trans hDiv9
    have hMaxPt : max 160000 (3002 * 1024 + w + 90000) ≤ 3200000 := max_le (by norm_num) (by linarith)
    linarith
  unfold redFSAuthTrLocalB; linarith

private theorem fsAuth_trCr_budget_le_fig8XS [BitCodec Pt] [SampleableType Pt] {n q : ℕ}
    (idOf : Party → IdentityKey) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6) :
    let qR := min (2 * q) (q + 2)
    let qB := fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf
    qB .cs + qB .tr + redFSAuthTrLocalB ℓ w q ≤ fig8XS ℓ n q := by
  intro qR qB
  have hCs := fsAuthRouterQBudget_cs_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) n q qR idOf hw192 (Nat.min_le_right _ _)
  have hTr := fsAuthRouterQBudget_tr_le (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) n q qR idOf hw192 hℓ
  have hLoc := redFSAuthTrLocalB_le (ℓ := ℓ) (w := w) (q := q) hw192
  unfold fig8XS; linarith

end BudgetLemmas

/-- Step budget expression for `.dl` and `.ij` arms parameterized by constant offset `cIn`. -/
@[expose] def redFSAuthDlIjRecvBOfCap (cIn ℓ w n q : ℕ) (qB : FSHdrTag → ℕ) : ℕ :=
  q * ((3002 * 1024 + w + 162000) + 370000000) +
    ((3002 * 1024 + w + 162000) +
      5 * max (3002 * 1024 + w + 13000) (3002 * 1024 + w + 112000) +
      2 * ((3002 * 1024 + w + 112000) + (3002 * 1024 + w + 38000)) +
      5 * ((q + 1) * (3002 * 1024 + w + 162000)) + 6) +
    max
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + cIn) / 9) / 32)) +
        1377 * ((((2 * n + 36 * ℓ + cIn) / 9) + 8) / w) +
        1746 * (((2 * n + 36 * ℓ + cIn) / 9) + 8) +
        25001 * (2 * (3002 * 1024 + w + 40000) + 20000) +
        (3002 * 1024 + w + 66000) + max 160000 (3002 * 1024 + w + 90000) +
        (3002 * 1024 + w + 90000) + (3002 * (18 * ℓ + 2 ^ 14) + w + 50000) + 650000)
      (4 * (q * ((3002 * 1024 + w + 162000) + 370000000)) + qB .cs + max (qB .ij) (qB .dl)) +
    max (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000)
      (3002 * 1024 + w + 162000)

/-- **Unconditional `.dl`/`.ij` step budget closure into `fig8XS ℓ n q`**. -/
theorem fsAuth_dlIj_budget_le_fig8XS {cIn ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} (idOf : Party → IdentityKey) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcIn : cIn ≤ 2 ^ 23) :
    let qR := min (2 * q) (q + 2)
    let qB := fsAuthRouterQBudget (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      ℓ w n q qR Pt idOf
    redFSAuthDlIjRecvBOfCap cIn ℓ w n q qB ≤ fig8XS ℓ n q := by
  intro qR qB
  have hw64 := hWin.1; have hw192 := hWin.2
  have hCs := fsAuthRouterQBudget_cs_le (ℓ := ℓ) (w := w) (n := n) (q := q) (qR := qR) (Pt := Pt)
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hw192 (Nat.min_le_right _ _)
  have hDl : qB .dl ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 :=
    fsAuthRouterQBudget_dlIj_core (ℓ := ℓ) (w := w) (n := n) (q := q) (qR := qR) (Pt := Pt)
      (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hWin hℓ false
  have hIj : qB .ij ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 :=
    fsAuthRouterQBudget_dlIj_core (ℓ := ℓ) (w := w) (n := n) (q := q) (qR := qR) (Pt := Pt)
      (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) idOf hWin hℓ true
  have hQTerm : q * ((3002 * 1024 + w + 162000) + 370000000) ≤ q * 373300000 :=
    Nat.mul_le_mul_left q (by linarith)
  have hEqMul : (q + 1) * (3002 * 1024 + w + 162000) ≤ (q + 1) * 3300000 :=
    Nat.mul_le_mul_left (q + 1) (by linarith)
  have hM1 : max (3002 * 1024 + w + 13000) (3002 * 1024 + w + 112000) ≤ 3200000 :=
    max_le (by linarith) (by linarith)
  have hMaxPt : max 160000 (3002 * 1024 + w + 90000) ≤ 3200000 := max_le (by linarith) (by linarith)
  have hDivW1 : (((2 * n + 36 * ℓ + cIn) / 9) + 8) / w ≤ (((2 * n + 36 * ℓ + cIn) / 9) + 8) / 64 :=
    Nat.div_le_div_left hw64 (by decide)
  have hDivW2 : (8 * ℓ + 2 ^ 18) / w ≤ (8 * ℓ + 2 ^ 18) / 64 := Nat.div_le_div_left hw64 (by decide)
  have _ := Nat.div_mul_le_self ℓ 32; have _ := Nat.div_mul_le_self (2 * n + 36 * ℓ + cIn) 9
  have _ := Nat.div_mul_le_self ((2 * n + 36 * ℓ + cIn) / 9) 32
  have _ := Nat.div_mul_le_self (((2 * n + 36 * ℓ + cIn) / 9) + 8) 64
  have _ := Nat.div_mul_le_self (8 * ℓ + 2 ^ 18) 64
  have hMaxQD : max (qB .ij) (qB .dl) ≤ 540 * n + 90000 * ℓ + 900000000 * (q + 2) + 400000000000 :=
    max_le hIj hDl
  have hT3 : max
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (((2 * n + 36 * ℓ + cIn) / 9) / 32)) +
        1377 * ((((2 * n + 36 * ℓ + cIn) / 9) + 8) / w) +
        1746 * (((2 * n + 36 * ℓ + cIn) / 9) + 8) +
        25001 * (2 * (3002 * 1024 + w + 40000) + 20000) +
        (3002 * 1024 + w + 66000) + max 160000 (3002 * 1024 + w + 90000) +
        (3002 * 1024 + w + 90000) + (3002 * (18 * ℓ + 2 ^ 14) + w + 50000) + 650000)
      (4 * (q * ((3002 * 1024 + w + 162000) + 370000000)) + qB .cs + max (qB .ij) (qB .dl)) ≤
      540 * n + 90000 * ℓ + 3000000000 * (q + 2) + 400000000000 :=
    max_le (by linarith) (by linarith)
  have hT4 : max (1377 * (3 * (ℓ / 32)) + 1377 * ((8 * ℓ + 2 ^ 18) / w) + 230000)
      (3002 * 1024 + w + 162000) ≤ 1000 * ℓ + 10000000 := max_le (by linarith) (by linarith)
  unfold redFSAuthDlIjRecvBOfCap fig8XS; linarith

/-! ## §5. Closed `hTrCr` (`redFSAuth_hTrCr_closed`) & `#47` Closers Parameterized Only by `hDlIj` -/

/-- **Completely closed `hTrCr` for `#47 redFSAuth`** at `fig8XS ℓ n q`. -/
theorem redFSAuth_hTrCr_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ)
    (hqep' : qep' ≤ q + 5) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep' + 2)) (hj : j < q + 1) :
    ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
      ((∃ p m rOpt, tq = .inl (.inl (.inl (.inl (p, m, rOpt))))) ∨ (∃ p, tq = .inr p)) →
      FsAuthHandleGoal ℓ n q hWin hLawfulPt C K idA idB Dh encPt encT decT lam
        stage la j qep' tL t k (fig8XS ℓ n q) tq := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by omega)
  exact redFSAuth_hTrCr_of_router hWin hℓ hW hLawfulPt hPt768 C K idA idB Dh encPt encT decT lam
    stage la j qep' tL t hqep' htL
    (routerQueryCert_fsAuth hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
      stage la j qep' tL t hqep' ht hj)
    fsAuth_rInv_of fsAuth_rInv_to
    (fun _ hu _ _ => ⟨hu, fun _ => fsAuth_wd_cs_le hWin hLawfulPt C K Dh encPt encT decT lam, fun _ => trivial⟩)
    (fun _ hu x _ hhdr hpm hloc =>
      ⟨hu, fun _ => fsAuth_wd_tr_le hWin hLawfulPt hPt768 C K Dh encPt encT decT lam x.2 hhdr hpm, fun _ => hloc⟩)
    (fun _ _ _ _ hq => hq.2) (fun _ _ _ _ hq => hq.2)
    (fsAuth_trCr_budget_le_fig8XS (idsOf idA idB) hWin.2 hℓ)

/-- **`Fig8SimPkg` for `#47 redFSAuth`** parameterized only by `hDlIj`. -/
noncomputable def redFSAuth_fig8SimPkg_of_dlIj {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q + 1) (stage la : Bool)
    (hDlIj : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      ∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
        ((∃ p c, tq = .inl (.inl (.inr (p, c)))) ∨ (∃ p c, tq = .inl (.inr (p, c)))) →
        FsAuthHandleGoal ℓ n q hWin hLawfulPt C K idA idB Dh encPt encT decT lam
          stage la j qep' tL t k (fig8XS ℓ n q) tq) :
    Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (fig8XS ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep
        q).fig8.redFSAuth stage la j tL t) := by
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hlen⟩ := hPtF; exact fun p => (hlen p).trans_le hk
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512 p).trans (by omega)
  have hqFits : Fits w (q + 9) := by
    have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW; unfold Fits at h ⊢; omega
  exact (redFSAuth_pkg26_of_core hWin hℓ hLawfulPt qep hW stage la j tL t htL ht
    fun qep' hqep' htL' ht' =>
      ((redFSAuth4ArmCert_of_arms hWin hLawfulPt C K idA idB Dh encPt encT decT lam stage la j
        qep' tL t (redFSAuthBInit w q) (fig8XI ℓ q) (fig8XS ℓ n q) (redFSAuthBInit_le_fig8XI hWin.2)
        (redFSAuth_init_substSrcOK hWin hℓ hW hLawfulPt hPt768 C K idA idB Dh encPt encT decT lam
          stage la j qep' tL t hqep' htL')
        (redFSAuth_hTrCr_closed hWin hℓ hW hLawfulPt hPt512 C K idA idB Dh encPt encT decT lam
          stage la j qep' tL t hqep' htL' ht' hj) (hDlIj qep' hqep' htL' ht')).toLiveCert).toCoreCert
        hqep' hqFits htL').mono_bounds le_rfl le_rfl (Nat.zero_le fig8XF)

/-- Kernel-checked `RAMWidthOK` witness for **Regime A**. -/
theorem redFSAuth_regimeA_hW :
    RAMWidthOK 64 (2 * sessionRAMTimeMax 64 105 100 (2 ^ 20)) (2 ^ 20) := by
  dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide

/-- Kernel-checked `RAMWidthOK` witness for **Regime B**. -/
theorem redFSAuth_regimeB_hW :
    RAMWidthOK 192 (2 * sessionRAMTimeMax 999999 (2 ^ 30 + 5) (2 ^ 30) (2 ^ 130)) (2 ^ 130) := by
  dsimp only [RAMWidthOK, sessionRAMTimeMax]; decide

end Computational.Proofs.WordRAM.Session.RedFSAuthPkgInst
