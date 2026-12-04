/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import BucketPRNGAuthDefs hooks and init appear in exported SessOK theorems
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import RedPRNG hooks and init appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers  -- proof-setup: allow-public-import Engine invariants and PureAuxBundle helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK  -- proof-setup: allow-public-import PRNG hook budgets and prngPureAuxBundle helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimPrngOps  -- proof-setup: allow-public-import prngSiteD, prngReAns, prngRawCap, and prngMCap appear in exported hook SessOK signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg and SessAdvUnliftSimHoles target types for #45 and #46
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst

/-!
# Concrete `SessOK` Hook & Init Certificates for `#46 RedPRNG` & `#45 BucketPRNGAuthDefs`
(`Session/Fig8SimPrngHooks`, C7C-PF)

**Not trusted.** Instantiates concrete `SessOK` certificates on `prngCertAns` / `prngQC` for all
7 `RedPRNG` hooks/init (**#46**) and all 10 `BucketPRNGAuthDefs` hooks/init (**#45**) at
`Bmax = prngBmax q`.

LEAVES: #45 (`redPRNGAuth`), #46 (`redPRNGPriv`).
-/
public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaHdrCtTy ckaHdrTy ckaPsTy ckaSMR)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngIface)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses partyEnc)
open CryptoGames.SM.Engine (cGsTy cRecTy)
open CryptoGames.SM.Construction (Mode healEpoch initPRNGEStateC prngCommitC prngEsTy
  prngFsRecvC prngFsSendC prngHsTy prngRevealC prngStartRecvC prngStartSendC prngVpTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp Env Expr IdKey Ty atomicSessionOps atomicSig lctT prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (initPRNGBucketAuthEStateC isHonestHdrPRNGBucketE prngBucketAuthCommitC prngBucketAuthEsTy
   prngBucketAuthForgedHdrRevealC prngBucketAuthFsRecvC prngBucketAuthFsSendC prngBucketAuthHsTy
   prngBucketAuthMainStartRecvC prngBucketAuthRevealC prngBucketAuthStage2RedEsTy
   prngBucketAuthStartRecvC prngBucketAuthStartSendC)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb fsAtomicB)
open Computational.Proofs.ReductionDsl.MacroLift (mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fig8CkaOpsShallow prngPureAuxBundle)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (CPS CVP EsInv InvMono VpInv
  vrCostSum vrCostSum_zero_none vrCostSum_zero_tset0)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CM CgsInv Fig8CkaSig
  fits_small_of_hw64)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (optPtBitsLe)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK (initPRNGBucketAuthEStateC_sessOK
  initPRNGEStateC_sessOK isHonestHdrPRNGBucketE_sessOK pbaRootBudget pbaStartRecvBranchBudget
  prngBucketAuthCommitC_sessOK prngBucketAuthForgedHdrRevealC_sessOK prngBucketAuthFsRecvC_sessOK
  prngBucketAuthFsSendC_sessOK prngBucketAuthMainStartRecvC_sessOK prngBucketAuthRevealC_sessOK
  prngBucketAuthStartRecvC_sessOK prngBucketAuthStartSendC_sessOK prngCommitC_sessOK
  prngFsRecvC_sessOK prngFsSendC_sessOK prngRevealC_sessOK prngStartRecvC_sessOK
  prngStartSendC_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts (prngReI)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngOps (ckaOp_ckaInitA_sessOK_prngQC
  ckaOp_ckaInitB_sessOK_prngQC ckaOp_ckaReceive_sessOK_prngQC ckaOp_ckaSend_sessOK_prngQC
  ckaOp_eqI_sessOK_prngQC ckaOp_eqT_sessOK_prngQC ckaOp_fsInitReceiver_sessOK_prngQC
  ckaOp_fsInitSender_sessOK_prngQC ckaOp_fsReceive_sessOK_prngQC ckaOp_fsSend_sessOK_prngQC
  ckaOp_lamI_sessOK_prngQC ckaOp_prngUp_sessOK_prngQC fits_prngBmax_head prngBmax prngBmax_eq
  prngFsRecvBudget prngFsSendBudget prngMCap prngMOutCap prngQuery_challPrf_sessOK_prngQC
  prngQuery_challPrng_sessOK_prngQC prngQuery_corr_sessOK_prngQC prngQuery_process_sessOK_prngQC
  prngRawCap prngReAns prngRrMsgOK prngRsvCost prngRsvOK prngSamp_ccoins_sessOK_prngQC
  prngSamp_k_sessOK_prngQC prngSamp_kc_sessOK_prngQC prngSiteD prngSsvOK prngWLen q_le_prngBmax)

attribute [local irreducible] prngSiteD

/-! ## §1. Abbreviations, Invariants, and Shared Lemmas -/

section PrngHooksAndRecvHandlers

/-- Canonical `prngPureAuxBundle` at `$ᵗ (BitVec 256)`. -/
noncomputable abbrev prngMB (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))

noncomputable abbrev PrngShallowIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

private def prngFsSendPre (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (x : (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × CM ℓ Pt)
    (_ : IdentityKey × IdentityKey) : Prop :=
  Fits w (x.1.2 + 1) ∧ optPtBitsLe 512 x.2.1.2 ∧
  x.2.2.1.2.1.length ≤ prngMCap ℓ ∧ optBytesLen x.2.2.1.2.2.2 ≤ prngMCap ℓ

private def prngFsSendPost (ℓ : ℕ) {Pt : Type}
    (x : (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × CM ℓ Pt)
    (_ : IdentityKey × IdentityKey)
    (res : (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  res.1.2 = x.1.2 + 1 ∧ res.2.1 = x.1.2 + 1 ∧
  res.2.2.1.1.length ≤ prngRawCap ℓ ∧ res.2.2.2 = x.2.2.1.2.2.1

private def prngFsRecvPre (ℓ w n q : ℕ) {Pt : Type} [BitCodec Pt]
    (x : (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (_ : IdentityKey × IdentityKey) : Prop :=
  Fits w (x.1.2.1 + maxForwardJumps + 1) ∧ Fits w (prngBmax q + maxForwardJumps) ∧
  x.2.2.2.1.1.length ≤ prngWLen ℓ n ∧ optPtBitsLe 512 x.2.1.2

private def prngFsRecvPost (ℓ q : ℕ) {Pt : Type}
    (x : (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (_ : IdentityKey × IdentityKey)
    (res : Option ((ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × CM ℓ Pt)) : Prop :=
  ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
    rs'.2.1 ≤ x.1.2.1 + maxForwardJumps + 1 ∧
    rs'.2.2.length ≤ min (prngBmax q) x.1.2.2.length + maxForwardJumps ∧
    i' ≤ prngBmax q ∧
    pub.2.1.length + optBytesLen pub.2.2.2 ≤ x.2.2.2.1.1.length + 8

private theorem pbaRootBudget_le (L : ℕ) :
    pbaRootBudget L 6400000 800000 800000 800000 800000 3250000 6 ≤ 3250000 * L + 14000000 := by
  dsimp only [pbaRootBudget]; omega

private theorem pbaStartRecvBranchBudget_le (L : ℕ) :
    pbaStartRecvBranchBudget L 3200000 6400000 800000 3250000 6 0 ≤ 3250000 * L + 25000000 := by
  dsimp only [pbaStartRecvBranchBudget]; omega

abbrev PrngHsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PbaHsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthHsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PrngEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PbaEsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PrngVpTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngVpTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PrngHdrTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  ckaHdrTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PrngHdrCtTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  ckaHdrCtTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PrngRecTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @cRecTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PrngPsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  ckaPsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PbaStage2EsTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  @prngBucketAuthStage2RedEsTy (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

abbrev PbaOutTy (ℓ : ℕ) (Pt : Type) : Ty (Fig8CkaSig ℓ Pt) :=
  .prod (ckaSMR (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (PbaStage2EsTy ℓ Pt)

abbrev prngSpecReI (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :=
  reSampI
    (sessBaseIface ℓ Pt (CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256))
      C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (CryptoGames.PRFPRNG.spec (BitVec 256) Pt (BitVec 256))
      C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)

theorem sessOK_to_spec {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w (aEnc ℓ Pt) A Wd P c Q B) :
    SessOK (I := prngSpecReI ℓ w Pt C K Dh encPt encT decT lam hw0)
      w (aEnc ℓ Pt) A Wd P c Q B := h

theorem sessOK_of_spec {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w}
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK (I := prngSpecReI ℓ w Pt C K Dh encPt encT decT lam hw0)
      w (aEnc ℓ Pt) A Wd P c Q B) :
    SessOK w (aEnc ℓ Pt) A Wd P c Q B := h

local macro "callPrngHook " fn:ident ℓ:ident w:ident q:ident Pt:ident hWin:ident
    C:ident K:ident Dh:ident encPt:ident encT:ident decT:ident idOf:ident lam:ident : term =>
  `($fn (ℓ := $ℓ) (w := $w) (Pt := $Pt)
      (C := $C) (K := $K) (Dh := $Dh)
      (encPt := $encPt) (encT := $encT) (decT := $decT) (lam := $lam)
      (I := prngTargetIface $ℓ $Pt) (hw0 := pos_of_ramWordWindow $hWin)
      (ckaInitA := (dhSchemeFb $Dh).initA) (ckaInitB := (dhSchemeFb $Dh).initB)
      (ckaSend := (dhSchemeFb $Dh).send) (ckaReceive := (dhSchemeFb $Dh).receive)
      (prngInit := (rootPRNG ($C).F $encPt).init) (prngUp := (rootPRNG ($C).F $encPt).up)
      (fsInitSender := (fsAtomicB $C $ℓ $encT $idOf (prngBmax $q)).initSender)
      (fsInitReceiver := (fsAtomicB $C $ℓ $encT $idOf (prngBmax $q)).initReceiver)
      (fsSend := (fsAtomicB $C $ℓ $encT $idOf (prngBmax $q)).send)
      (fsReceive := (fsAtomicB $C $ℓ $encT $idOf (prngBmax $q)).receive)
      (eqT := @BEq.beq _ instBEqOfDecidableEq) (eqI := @BEq.beq _ instBEqOfDecidableEq)
      (eqM := @BEq.beq _ instBEqOfDecidableEq) (eqE := @BEq.beq _ instBEqOfDecidableEq)
      (lamSrc := $lam) (defaultE := default)
      (sampKR := $ᵗ (BitVec 256)) (sampKC := $ᵗ (BitVec 256))
      (sampCCoins := $ᵗ (BitVec 256)) (sampI := $ᵗ $Pt) (sampK := $ᵗ (BitVec 256))
      (prngMB $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q)))

/-- Step-indexed `prngHsTy` invariant (`True`). -/
@[expose] def prngHsOK {ℓ : ℕ} {Pt : Type} (_k : ℕ)
    (_h : (mapTy (fSortCKA ℓ Pt) (PrngHsTy ℓ Pt)).denote) : Prop := True

/-- Step-indexed `prngBucketAuthHsTy` invariant: every bucket has length `≤ k + 1`. -/
@[expose] def pbaHsOK {ℓ : ℕ} {Pt : Type} (k : ℕ)
    (h : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote) : Prop :=
  ∀ j, (h.2.1 j).length ≤ k + 1

/-- Honest message byte-length predicate (`prngMCap ℓ` on `.tr` / `.ch`). -/
@[expose] def prngMOK {ℓ : ℕ} {Pt : Type} (m : CM ℓ Pt) : Prop :=
  m.1.2.1.length ≤ prngMCap ℓ ∧ optBytesLen m.1.2.2.2 ≤ prngMCap ℓ

/-- Honest ciphertext byte-length predicate (`prngRawCap ℓ`). -/
@[expose] def prngCtOK {ℓ : ℕ} {Pt : Type} (c : (lctT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  c.2.1.1.length ≤ prngRawCap ℓ

/-- Revealed `PartyState` invariant for Arm 2 `Fig8ROutBound` & `Fig8RMatch`. -/
@[expose] def prngPsOK {ℓ : ℕ} {Pt : Type} (q : ℕ) (st : CPS ℓ Pt) : Prop :=
  st.2.2.2.2.2.2 ≤ q ∧
  (∀ j, st.2.2.2.2.2.2 < j → st.2.2.2.1 j = none) ∧
  vrCostSum prngRsvCost st.2.2.2.2.2.2 st.2.2.2.1 ≤ (q + 2) * 50000

theorem prngInvMono {ℓ : ℕ} {Pt : Type} :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig))
      (ssvT := .base .ss) (rsvT := .base .rs) (hsT := PrngHsTy ℓ Pt)
      (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngHsOK where
  γ_mono _ _ _ := trivial
  sv_mono _ _ _ := trivial
  ssv_mono hk _ h := le_trans h hk
  rsv_mono hk _ h := le_trans h (Nat.mul_le_mul_right _ hk)
  hs_mono _ _ _ := trivial

theorem pbaInvMono {ℓ : ℕ} {Pt : Type} :
    InvMono (ℓ := ℓ) (Pt := Pt) (γvT := .base .γ) (svT := .opt (.base .sig))
      (ssvT := .base .ss) (rsvT := .base .rs) (hsT := PbaHsTy ℓ Pt)
      (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK pbaHsOK where
  γ_mono _ _ _ := trivial
  sv_mono _ _ _ := trivial
  ssv_mono hk _ h := le_trans h hk
  rsv_mono hk _ h := le_trans h (Nat.mul_le_mul_right _ hk)
  hs_mono hk _ h j := le_trans (h j) (Nat.add_le_add_right hk 1)

theorem healEpoch_le_of_admissible {b : ℕ} {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) b) :
    healEpoch tL ≤ b + 3 := by
  dsimp only [admissibleLastLeakGuesses] at htL
  rcases Finset.mem_insert.mp htL with rfl | hmem
  · dsimp only [healEpoch]; omega
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hmem
    have hlt : l < b + 1 - (2 + 1) := Finset.mem_range.mp hl
    dsimp only [healEpoch]; omega

theorem opt_tL_le_of_admissible {Δ b : ℕ} (hΔ : 1 ≤ Δ) {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses Δ b) :
    ∀ l, tL = some l → l < b := by
  intro l hl; subst hl
  dsimp only [admissibleLastLeakGuesses] at htL
  rcases Finset.mem_insert.mp htL with hnone | hmem
  · cases hnone
  · obtain ⟨l', hl', heq⟩ := Finset.mem_image.mp hmem
    cases heq
    have hlt : l < b + 1 - Δ := Finset.mem_range.mp hl'
    omega

theorem psOK_of_vpInv {ℓ q k : ℕ} {Pt : Type} [BitCodec Pt] (hk : k ≤ q)
    {vp : CVP ℓ Pt (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs)}
    (hvp : VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
      0 maxForwardJumps 512 k vp)
    {σ : BitVec 256} :
    prngPsOK q (vp.1, σ, vp.2.2.1, vp.2.2.2.1, vp.2.2.2.2.1, vp.2.2.2.2.2.1, vp.2.2.2.2.2.2) := by
  obtain ⟨htc, _, hvrNone, _, _, _, _, hvrSum⟩ := hvp
  dsimp only [prngPsOK]
  refine ⟨le_trans htc hk, hvrNone, ?_⟩
  have h1 : k * maxForwardJumps ≤ (q + 2) * 50000 := by dsimp only [maxForwardJumps]; nlinarith
  omega

/-! ### Private Shared Proof Combinators for `#46` & `#45` -/

private theorem fsSendPre_of {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k ≤ q) {ss : (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {hdr : ℕ × Option Pt} {m : CM ℓ Pt} {aux : IdentityKey × IdentityKey}
    (hss' : prngSsvOK k ss) (hhdr' : hdr.1 ≤ k + 1 ∧ optPtBitsLe 512 hdr.2) (hm' : prngMOK m) :
    prngFsSendPre ℓ w (ss, hdr, m) aux := by
  have hB := fits_prngBmax_head hWin hW
  have hkB : k ≤ prngBmax q := le_trans hk (q_le_prngBmax q)
  rcases ss with ⟨_, sIdx⟩; change ℕ at sIdx
  have hs0 : sIdx ≤ k := hss'
  exact ⟨lt_of_le_of_lt (show sIdx + 1 ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB,
    hhdr'.2, hm'.1, hm'.2⟩

private theorem fsSendPost_to {ℓ k : ℕ} {Pt : Type}
    {ss : (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {hdr : ℕ × Option Pt} {m : CM ℓ Pt} {aux : IdentityKey × IdentityKey}
    {sc : (ReductionDsl.fsSendStT (ℓ := ℓ) (Pt := Pt)).denote × (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    (hss' : prngSsvOK k ss) (hpost : prngFsSendPost ℓ (ss, hdr, m) aux sc) :
    prngSsvOK (k + 1) sc.1 ∧ prngCtOK sc.2 := by
  rcases ss with ⟨_, sIdx⟩; rcases sc with ⟨⟨_, vIdx⟩, ct⟩; change ℕ at sIdx vIdx
  have hs0 : sIdx ≤ k := hss'; have hv1 : vIdx = sIdx + 1 := hpost.1
  exact ⟨show vIdx ≤ k + 1 by omega, hpost.2.2.1⟩

private theorem fsRecvPre_of {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hk : k ≤ q) {rs : (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {hdr : ℕ × Option Pt} {e : (lctT (ℓ := ℓ) (Pt := Pt)).denote} {aux : IdentityKey × IdentityKey}
    (hrs1 : prngRsvOK k rs) (hhdr' : hdr.1 ≤ k + 1 ∧ optPtBitsLe 512 hdr.2)
    (he' : e.2.1.1.length ≤ prngWLen ℓ n) :
    prngFsRecvPre ℓ w n q (rs, hdr, e) aux := by
  have hB := fits_prngBmax_head hWin hW
  have hB_ge : q * 25001 + 25001 ≤ prngBmax q := by dsimp only [prngBmax, maxForwardJumps]; omega
  have hmfj : maxForwardJumps = 25000 := rfl
  rcases rs with ⟨_, rIdx, _⟩; change ℕ at rIdx
  have hrsNat : rIdx ≤ k * 25001 := hrs1
  have hkM : k * 25001 ≤ q * 25001 := Nat.mul_le_mul_right 25001 hk
  exact ⟨lt_of_le_of_lt (show rIdx + maxForwardJumps + 1 ≤ prngBmax q + 2 * maxForwardJumps + 100 by rw [hmfj]; omega) hB,
    lt_of_le_of_lt (show prngBmax q + maxForwardJumps ≤ prngBmax q + 2 * maxForwardJumps + 100 by omega) hB,
    he', hhdr'.2⟩

private theorem fsRecvPost_to {ℓ n q k : ℕ} {Pt : Type}
    {rs : (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {hdr : ℕ × Option Pt} {e : (lctT (ℓ := ℓ) (Pt := Pt)).denote} {aux : IdentityKey × IdentityKey}
    {r : Option ((ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × CM ℓ Pt)}
    {v' : (ReductionDsl.fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote} {idx : ℕ} {mOut : CM ℓ Pt}
    (hrs1 : prngRsvOK k rs) (he' : e.2.1.1.length ≤ prngWLen ℓ n)
    (hpost : prngFsRecvPost ℓ q (rs, hdr, e) aux r) (h2 : r = some (v', idx, mOut)) :
    prngRsvOK (k + 1) v' ∧ prngRsvCost v' ≤ prngRsvCost rs + maxForwardJumps ∧
      prngRrMsgOK q ℓ n (idx, mOut) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  rcases rs with ⟨rCk, rIdx, rSk⟩; rcases v' with ⟨vCk, vIdx, vSk⟩; change ℕ at rIdx vIdx
  have hrsNat : rIdx ≤ k * 25001 := hrs1
  obtain ⟨hlst, hlen, hi, hpub⟩ := hpost (vCk, vIdx, vSk) idx mOut.1 mOut.2 h2
  have hvNat : vIdx ≤ rIdx + maxForwardJumps + 1 := hlst
  refine ⟨?_, le_trans hlen (Nat.add_le_add_right (Nat.min_le_right _ _) _), hi, ?_⟩
  · show vIdx ≤ (k + 1) * 25001
    have : (k + 1) * 25001 = k * 25001 + 25001 := by omega
    rw [hmfj] at hvNat; omega
  · rcases e with ⟨_, ⟨eSer, _⟩, _⟩; rcases mOut with ⟨⟨_, mPq, _, mAd⟩, _⟩
    change List (BitVec 8) at eSer mPq; change Option (List (BitVec 8)) at mAd
    have : eSer.length ≤ prngWLen ℓ n := he'
    have : mPq.length + optBytesLen mAd ≤ eSer.length + 8 := hpub
    dsimp only [prngMOutCap]; omega

private theorem initCgsInv_of_or {ℓ qep' q : ℕ} {Pt : Type} [BitCodec Pt]
    {g : (mapTy (fSortCKA ℓ Pt) (cGsTy (PrngVpTy ℓ Pt))).denote}
    (hor :
      (∃ b γA γB,
        g = (((partyEnc .A, none, none, (fun _ => none), γA, none, 0),
              (partyEnc .B, none, none, (fun _ => none), γB, none, 0)),
             b, false, (0, 0), (0, 0), none, [], [],
             ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], [])) ∨
      (∃ b γA γB σv, ∃ (_ : BitVec 256), ∃ ssB rsA,
        ssB.2 = 0 ∧ (rsA.2.1 = 0 ∧ rsA.2.2 = []) ∧
        g = (((partyEnc .A, σv, none, (fun j => if j = 0 then some rsA else none), γA, none, 0),
              (partyEnc .B, σv, some ssB, (fun _ => none), γB, none, 0)),
             b, false, (0, 0), (0, 0), none, [], [],
             ((fun _ _ => false), (fun _ _ => false)), ((fun _ => 0), (fun _ => 0)), [], []))) :
    CgsInv (VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
      0 maxForwardJumps 512 0) qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) g := by
  rcases hor with ⟨b, γA, γB, rfl⟩ | ⟨b, γA, γB, σv, _, ssB, rsA, hss0, hrs0, rfl⟩
  · dsimp only [CgsInv, VpInv]
    refine ⟨⟨le_rfl, trivial, (fun _ _ => rfl), trivial, trivial, (fun _ h => by cases h),
      (fun _ _ _ h => by cases h), by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩,
      ⟨le_rfl, trivial, (fun _ _ => rfl), trivial, trivial, (fun _ h => by cases h),
        (fun _ _ _ h => by cases h), by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩,
      Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => by cases h), le_rfl,
      (fun _ h => by cases h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩),
      le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩
  · dsimp only [CgsInv, VpInv]
    refine ⟨⟨le_rfl, trivial,
      (fun j hj => by have hne : j ≠ 0 := Nat.ne_of_gt hj; simp only [hne, ↓reduceIte]),
      trivial, trivial, (fun _ h => by cases h),
      (fun j hj rs hrs => by
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0; simp only [↓reduceIte, Option.some.injEq] at hrs
        subst hrs; dsimp only [prngRsvOK]; rw [hrs0.1]; exact Nat.zero_le _),
      by rw [vrCostSum_zero_tset0]; dsimp only [prngRsvCost]; rw [hrs0.2]; exact Nat.zero_le _⟩,
      ⟨le_rfl, trivial, (fun _ _ => rfl), trivial, trivial,
        (fun ss hss => by injection hss with hss; subst hss; dsimp only [prngSsvOK]; rw [hss0]),
        (fun _ _ _ h => by cases h), by rw [vrCostSum_zero_none]; exact Nat.zero_le _⟩,
      Nat.zero_le _, Nat.zero_le _, le_rfl, le_rfl, (fun _ h => by cases h), le_rfl,
      (fun _ h => by cases h), le_rfl, (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩),
      le_rfl, (fun _ h => by cases h), le_rfl, (fun _ h => by cases h)⟩

private theorem fsSendOp_ok {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) :
    SessOK (I := prngSpecReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ => prngFsSendPre ℓ w (envHd ρ) (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro .fsSend))
      (fun ρ y => prngFsSendPost ℓ (envHd ρ) (envHd (envTl ρ)) y) (prngFsSendBudget ℓ) :=
  sessOK_to_spec ((ckaOp_fsSend_sessOK_prngQC hWin hℓ hLawfulPt hPt C K Dh encPt encT decT idOf lam
    (prngBmax q) ($ᵗ (BitVec 256))).conseq
    (fun ρ => by rcases envHd ρ with ⟨ss, hdr, pub, _⟩; exact id) (fun _ _ _ h => h) le_rfl)

private theorem fsRecvOp_ok {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey) (lam : Pt) :
    SessOK (I := prngSpecReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ => prngFsRecvPre ℓ w n q (envHd ρ) (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)).opMacro (.fsReceive (prngBmax q))))
      (fun ρ y => prngFsRecvPost ℓ q (envHd ρ) (envHd (envTl ρ)) y) (prngFsRecvBudget ℓ n) :=
  sessOK_to_spec ((ckaOp_fsReceive_sessOK_prngQC hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT
    idOf lam ($ᵗ (BitVec 256))).conseq
    (fun ρ => by rcases envHd ρ with ⟨rs, hdr, _, wsc⟩; exact id) (fun _ _ _ h => h) le_rfl)

local macro "pOp " fn:ident : term =>
  let hWin := Lean.mkIdent `hWin; let hLawfulPt := Lean.mkIdent `hLawfulPt
  let hPt := Lean.mkIdent `hPt; let C := Lean.mkIdent `C; let K := Lean.mkIdent `K
  let Dh := Lean.mkIdent `Dh; let encPt := Lean.mkIdent `encPt; let encT := Lean.mkIdent `encT
  let decT := Lean.mkIdent `decT; let idOf := Lean.mkIdent `idOf; let lam := Lean.mkIdent `lam
  let q := Lean.mkIdent `q
  `(sessOK_to_spec ($fn $hWin $hLawfulPt $hPt $C $K $Dh $encPt $encT $decT $idOf $lam (prngBmax $q) ($ᵗ (BitVec 256))))

local macro "pOpNoPt " fn:ident : term =>
  let hWin := Lean.mkIdent `hWin; let hLawfulPt := Lean.mkIdent `hLawfulPt
  let C := Lean.mkIdent `C; let K := Lean.mkIdent `K; let Dh := Lean.mkIdent `Dh
  let encPt := Lean.mkIdent `encPt; let encT := Lean.mkIdent `encT; let decT := Lean.mkIdent `decT
  let idOf := Lean.mkIdent `idOf; let lam := Lean.mkIdent `lam; let q := Lean.mkIdent `q
  `(sessOK_to_spec ($fn $hWin $hLawfulPt $C $K $Dh $encPt $encT $decT $idOf $lam (prngBmax $q) ($ᵗ (BitVec 256))))

local macro "SOKP " P:term:arg c:term:arg Q:term:arg B:term:arg : term =>
  let w := Lean.mkIdent `w; let ℓ := Lean.mkIdent `ℓ; let Pt := Lean.mkIdent `Pt
  let hWin := Lean.mkIdent `hWin; let hLawfulPt := Lean.mkIdent `hLawfulPt
  let C := Lean.mkIdent `C; let K := Lean.mkIdent `K; let Dh := Lean.mkIdent `Dh
  let encPt := Lean.mkIdent `encPt; let encT := Lean.mkIdent `encT; let decT := Lean.mkIdent `decT
  let lam := Lean.mkIdent `lam
  `(SessOK $w (aEnc $ℓ $Pt) (prngReAns (ℓ := $ℓ) $hWin $C $K $Dh $encPt $encT $decT $lam)
      (prngSiteD $hWin $hLawfulPt $C $K $Dh $encPt $encT $decT $lam) $P $c $Q $B)

local macro "lEP " e:term:arg : term =>
  let ℓ := Lean.mkIdent `ℓ; let Pt := Lean.mkIdent `Pt; let hWin := Lean.mkIdent `hWin
  let C := Lean.mkIdent `C; let K := Lean.mkIdent `K; let Dh := Lean.mkIdent `Dh
  let encPt := Lean.mkIdent `encPt; let encT := Lean.mkIdent `encT; let decT := Lean.mkIdent `decT
  let idOf := Lean.mkIdent `idOf; let lam := Lean.mkIdent `lam; let q := Lean.mkIdent `q
  `(liftReE $C $K $Dh $encPt $encT $decT $lam (prngTargetIface $ℓ $Pt) (pos_of_ramWordWindow $hWin)
      (compilePureAuxExpr (prngMB $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q)) $e))

local macro "lCP " c:term:arg : term =>
  let ℓ := Lean.mkIdent `ℓ; let Pt := Lean.mkIdent `Pt; let hWin := Lean.mkIdent `hWin
  let C := Lean.mkIdent `C; let K := Lean.mkIdent `K; let Dh := Lean.mkIdent `Dh
  let encPt := Lean.mkIdent `encPt; let encT := Lean.mkIdent `encT; let decT := Lean.mkIdent `decT
  let idOf := Lean.mkIdent `idOf; let lam := Lean.mkIdent `lam; let q := Lean.mkIdent `q
  `(liftReC $C $K $Dh $encPt $encT $decT $lam (prngTargetIface $ℓ $Pt) (pos_of_ramWordWindow $hWin)
      (compilePureAuxComp (prngMB $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q)) $c))

local macro "OpP" : term =>
  let ℓ := Lean.mkIdent `ℓ; let Pt := Lean.mkIdent `Pt; let C := Lean.mkIdent `C
  let Dh := Lean.mkIdent `Dh; let encPt := Lean.mkIdent `encPt; let encT := Lean.mkIdent `encT
  let idOf := Lean.mkIdent `idOf; let lam := Lean.mkIdent `lam; let q := Lean.mkIdent `q
  `(fig8CkaOpsShallow $ℓ $Pt $C $Dh $encPt $encT $idOf $lam (prngBmax $q))

/-! ### §2. Concrete `SessOK` Instances for `#46` (`RedPRNG`: 6 Hooks + `initPRNGEStateC`) -/

/-- **Hook 1/7 (`#46`, `prngFsSendC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngFsSendC_sessOK_prngQC {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PrngHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (ssE : Expr OpP Γ (.base .ss))
    (hdrE : Expr OpP Γ (PrngHdrTy ℓ Pt)) (mE : Expr OpP Γ (.base .msg))
    (pairE : Expr OpP Γ (.opt (.prod (.base .msg) (.base .msg))))
    {Bh Bss Bhdr Bm : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => prngHsOK k hv) Bh)
    (hss : SOKP P (lEP ssE) (fun _ ssv => prngSsvOK k ssv) Bss)
    (hhdr : SOKP P (lEP hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) Bhdr)
    (hm : SOKP P (lEP mE) (fun _ mv => prngMOK mv) Bm) :
    SOKP P (lCP (prngFsSendC hE ctxE pE tE ssE hdrE mE pairE))
      (fun _ y => prngHsOK (k + 1) y.2 ∧
        ∀ v' ct, y.1 = some (v', ct) → prngSsvOK (k + 1) v' ∧ prngCtOK ct)
      (Bh + Bss + Bhdr + Bm + prngFsSendBudget ℓ) :=
  (sessOK_of_spec ((callPrngHook prngFsSendC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (sessOK_to_spec hh) (sessOK_to_spec hss) (sessOK_to_spec hhdr) (sessOK_to_spec hm)
    (fsSendOp_ok hWin hℓ hLawfulPt hPt C K Dh encPt encT decT idOf lam)
    (fun _ _ _ _ _ hss' hhdr' hm' => fsSendPre_of hWin hW hk hss' hhdr' hm'))).conseq
    (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, hss', _, _, _, hpost, hyEq⟩ => by
      subst hyEq; refine ⟨trivial, fun v' ct hEq => ?_⟩
      injection hEq with hEq; subst hEq; exact fsSendPost_to hss' hpost)
    le_rfl

/-- **Hook 2/7 (`#46`, `prngFsRecvC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngFsRecvC_sessOK_prngQC {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PrngHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (rsE : Expr OpP Γ (.base .rs))
    (hdrE : Expr OpP Γ (PrngHdrTy ℓ Pt)) (eE : Expr OpP Γ (.base .ct))
    (recE : Expr OpP Γ (.opt (PrngRecTy ℓ Pt)))
    {Bh Brs Bhdr Be : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => prngHsOK k hv) Bh)
    (hrs : SOKP P (lEP rsE) (fun ρ rsv => prngRsvOK k rsv ∧
      rsv = (compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) rsE).eval ρ) Brs)
    (hhdr : SOKP P (lEP hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) Bhdr)
    (he : SOKP P (lEP eE) (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ prngWLen ℓ n) Be) :
    SOKP P (lCP (prngFsRecvC (prngBmax q) hE ctxE pE tE rsE hdrE eE recE))
      (fun ρh y => prngHsOK (k + 1) y.2 ∧
        ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          prngRsvOK (k + 1) v' ∧
          prngRsvCost v' ≤
            prngRsvCost ((compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) rsE).eval ρh) +
              maxForwardJumps ∧
          prngRrMsgOK q ℓ n (idx, mOut))
      (Bh + Brs + Bhdr + Be + prngFsRecvBudget ℓ n) :=
  (sessOK_of_spec ((callPrngHook prngFsRecvC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (prngBmax q) (sessOK_to_spec hh) (sessOK_to_spec hrs) (sessOK_to_spec hhdr) (sessOK_to_spec he)
    (fsRecvOp_ok hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam)
    (fun _ _ _ _ _ ⟨hrs1, _⟩ hhdr' he' => fsRecvPre_of hWin hW hk hrs1 hhdr' he'))).conseq
    (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, ⟨hrs1, hrsEq⟩, _, he', _, hpost, hyEq⟩ => by
      subst hyEq; refine ⟨trivial, fun inner v' idx mOut h1 h2 => ?_⟩
      injection h1 with h1; subst h1; rw [← hrsEq]; exact fsRecvPost_to hrs1 he' hpost h2)
    le_rfl

/-- **Hook 3/7 (`#46`, `prngCommitC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngCommitC_sessOK_prngQC {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PrngHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (oldE newE : Expr OpP Γ (PrngVpTy ℓ Pt))
    {Bh Bnew : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => prngHsOK (k + 1) hv) Bh)
    (hnew : SOKP P (lEP newE) (fun _ nv => VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
      0 maxForwardJumps 512 (k + 1) nv) Bnew) :
    SOKP P (lCP (prngCommitC hE ctxE pE oldE newE))
      (fun _ y => prngHsOK (k + 1) y.2 ∧
        ∀ new', y.1 = some new' → VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
          0 maxForwardJumps 512 (k + 1) new')
      (Bh + Bnew) :=
  (sessOK_of_spec ((callPrngHook prngCommitC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (sessOK_to_spec hh) (sessOK_to_spec hnew))).conseq (fun _ h => h)
    (fun _ y _ ⟨vp, _, hvp, _, hyEq⟩ => by
      subst hyEq; exact ⟨trivial, fun new' hEq => by injection hEq with hEq; exact hEq ▸ hvp⟩)
    le_rfl

/-- **Hook 4/7 (`#46`, `prngRevealC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngRevealC_sessOK_prngQC {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PrngHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (vpE : Expr OpP Γ (PrngVpTy ℓ Pt))
    {Bh Bvp : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => prngHsOK k hv) Bh)
    (hvp : SOKP P (lEP vpE) (fun _ v => VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
      0 maxForwardJumps 512 k v) Bvp) :
    SOKP P (lCP (prngRevealC hE ctxE pE vpE))
      (fun _ y => prngHsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → prngPsOK q st) (Bh + Bvp) :=
  (sessOK_of_spec ((callPrngHook prngRevealC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (sessOK_to_spec hh) (sessOK_to_spec hvp))).conseq (fun _ h => h)
    (fun _ y _ ⟨_, _, _, hvp', _, hst⟩ =>
      ⟨trivial, fun _ h1 => by obtain ⟨_, rfl⟩ := hst _ h1; exact psOK_of_vpInv hk hvp'⟩)
    le_rfl

/-- **Hook 5/7 (`#46`, `prngStartSendC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngStartSendC_sessOK_prngQC {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (mo : Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PrngHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (γE : Expr OpP Γ (.base .γ))
    (σvE : Expr OpP Γ (.opt (.base .sig))) (rE : Expr OpP Γ (.opt (.base .ccoins)))
    {Bh Bt Bγ Bσv Br : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => prngHsOK k hv) Bh)
    (ht : SOKP P (lEP tE) (fun _ tv => tv ≤ k + 1) Bt)
    (hγ : SOKP P (lEP γE) (fun _ _ => True) Bγ)
    (hσv : SOKP P (lEP σvE) (fun _ _ => True) Bσv)
    (hr : SOKP P (lEP rE) (fun _ _ => True) Br) :
    SOKP P (lCP (prngStartSendC mo hE ctxE pE tE γE σvE rE))
      (fun _ y => prngHsOK (k + 1) y.2 ∧
        ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
          (BitCodec.encode T').length ≤ 512 ∧ True ∧ True ∧ prngSsvOK k ss)
      (Bh + Bt + Bγ + Bσv + Br + 52000000) :=
  (sessOK_of_spec ((callPrngHook prngStartSendC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    mo htStar htH (FsInitSPost := fun _ _ s => s.2 = 0)
    (sessOK_to_spec hh) (sessOK_to_spec (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (sessOK_to_spec hγ) (sessOK_to_spec hσv) (sessOK_to_spec hr)
    (pOp prngSamp_ccoins_sessOK_prngQC) (pOp ckaOp_ckaSend_sessOK_prngQC)
    (pOpNoPt ckaOp_fsInitSender_sessOK_prngQC) (pOp ckaOp_prngUp_sessOK_prngQC)
    (pOp prngQuery_process_sessOK_prngQC) (pOp prngQuery_challPrng_sessOK_prngQC)
    (pOp prngQuery_challPrf_sessOK_prngQC) (pOp prngQuery_corr_sessOK_prngQC))).conseq
    (fun _ h => h)
    (fun _ _ _ hss => ⟨trivial, fun _ T' _ _ hsome =>
      let ⟨_, hss0⟩ := hss _ _ _ _ hsome
      ⟨hPt T', trivial, trivial, by dsimp only [prngSsvOK]; rw [hss0]; exact Nat.zero_le k⟩⟩)
    (by omega)

/-- **Hook 6/7 (`#46`, `prngStartRecvC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngStartRecvC_sessOK_prngQC {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (mo : Mode) (htStar : Fits w mo.tStar)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PrngHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (γE : Expr OpP Γ (.base .γ))
    (σvE : Expr OpP Γ (.opt (.base .sig))) (tnE : Expr OpP Γ (.base .t))
    {Bh Bt Bγ Btn : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => prngHsOK k hv) Bh)
    (ht : SOKP P (lEP tE) (fun _ tv => tv ≤ k + 1) Bt)
    (hγ : SOKP P (lEP γE) (fun _ _ => True) Bγ)
    (htn : SOKP P (lEP tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) Btn) :
    SessOK (t := mapTy (fSortCKA ℓ Pt)
        ((.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs))))) (PrngHsTy ℓ Pt)) :
          Ty (Fig8CkaSig ℓ Pt)))
      w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (lCP (prngStartRecvC mo hE ctxE pE tE γE σvE tnE :
        Comp _ (PrngShallowIface ℓ Pt) _
          (.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs))))) (PrngHsTy ℓ Pt))))
      (fun _ y => prngHsOK k y.2 ∧
        ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) →
          True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0)
      (Bh + Bt + Bγ + Btn + 11000000) :=
  (sessOK_of_spec ((callPrngHook prngStartRecvC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    mo htStar (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = [])
    (sessOK_to_spec hh) (sessOK_to_spec (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (sessOK_to_spec hγ) (sessOK_to_spec (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (pOp ckaOp_eqT_sessOK_prngQC) (pOp ckaOp_ckaReceive_sessOK_prngQC)
    (pOpNoPt ckaOp_fsInitReceiver_sessOK_prngQC) (pOp prngQuery_challPrf_sessOK_prngQC))).conseq
    (fun _ h => h)
    (fun _ _ _ hrs => ⟨trivial, fun _ _ _ _ h1 h2 =>
      let ⟨_, hrs0⟩ := hrs _ _ _ (h2 ▸ h1)
      ⟨trivial, trivial, by dsimp only [prngRsvOK]; rw [hrs0.1]; exact Nat.zero_le _,
        by dsimp only [prngRsvCost]; rw [hrs0.2]; rfl⟩⟩)
    (by omega)

/-- **Init 7/7 (`#46`, `initPRNGEStateC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem initPRNGEStateC_sessOK_prngQC {ℓ w qep' q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (mo : Mode) (htStar : Fits w mo.tStar) (htH : Fits w mo.tH)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (bE : Expr OpP Γ .bool) {Bb : ℕ}
    (hb : SOKP P (lEP bE) (fun _ _ => True) Bb) :
    SOKP P (lCP (initPRNGEStateC mo bE))
      (fun _ es => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        prngHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) es)
      (Bb + 30000000) :=
  (sessOK_of_spec ((callPrngHook initPRNGEStateC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    mo htStar htH
    (FsInitSPost := fun _ _ s => s.2 = 0) (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = [])
    (sessOK_to_spec hb)
    (pOp prngSamp_kc_sessOK_prngQC) (pOp ckaOp_lamI_sessOK_prngQC)
    (pOp ckaOp_ckaInitA_sessOK_prngQC) (pOpNoPt ckaOp_ckaInitB_sessOK_prngQC)
    (pOpNoPt ckaOp_fsInitSender_sessOK_prngQC) (pOpNoPt ckaOp_fsInitReceiver_sessOK_prngQC)
    (pOp ckaOp_prngUp_sessOK_prngQC) (pOp prngQuery_process_sessOK_prngQC)
    (pOp prngQuery_challPrng_sessOK_prngQC) (pOp prngQuery_challPrf_sessOK_prngQC)
    (pOp prngQuery_corr_sessOK_prngQC))).conseq
    (fun _ h => h) (fun _ _ _ hor => ⟨initCgsInv_of_or hor, trivial⟩) (by omega)

/-! ### §3. Concrete `SessOK` Instances for `#45` (`BucketPRNGAuthDefs`: 9 Hooks + `initPRNGBucketAuthEStateC`) -/

/-- **Hook 1/10 (`#45`, `prngBucketAuthFsSendC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthFsSendC_sessOK_prngQC {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (ssE : Expr OpP Γ (.base .ss))
    (hdrE : Expr OpP Γ (PrngHdrTy ℓ Pt)) (mE : Expr OpP Γ (.base .msg))
    (pairE : Expr OpP Γ (.opt (.prod (.base .msg) (.base .msg))))
    {Bh Bss Bhdr Bm : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => pbaHsOK (k + 1) hv) Bh)
    (hss : SOKP P (lEP ssE) (fun _ ssv => prngSsvOK k ssv) Bss)
    (hhdr : SOKP P (lEP hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) Bhdr)
    (hm : SOKP P (lEP mE) (fun _ mv => prngMOK mv) Bm) :
    SOKP P (lCP (prngBucketAuthFsSendC hE ctxE pE tE ssE hdrE mE pairE))
      (fun _ y => pbaHsOK (k + 1) y.2 ∧
        ∀ v' ct, y.1 = some (v', ct) → prngSsvOK (k + 1) v' ∧ prngCtOK ct)
      (Bh + Bss + Bhdr + Bm + prngFsSendBudget ℓ) :=
  (sessOK_of_spec ((callPrngHook prngBucketAuthFsSendC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (sessOK_to_spec hh) (sessOK_to_spec hss) (sessOK_to_spec hhdr) (sessOK_to_spec hm)
    (fsSendOp_ok hWin hℓ hLawfulPt hPt C K Dh encPt encT decT idOf lam)
    (fun _ _ _ _ _ hss' hhdr' hm' => fsSendPre_of hWin hW hk hss' hhdr' hm'))).conseq
    (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, hss', _, _, hh', hpost, hyEq⟩ => by
      subst hyEq; refine ⟨hh', fun v' ct hEq => ?_⟩
      injection hEq with hEq; subst hEq; exact fsSendPost_to hss' hpost)
    le_rfl

/-- **Hook 2/10 (`#45`, `prngBucketAuthFsRecvC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthFsRecvC_sessOK_prngQC {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    {hsIn : (mapTy (fSortCKA ℓ Pt) (PbaHsTy ℓ Pt)).denote → Prop}
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (rsE : Expr OpP Γ (.base .rs))
    (hdrE : Expr OpP Γ (PrngHdrTy ℓ Pt)) (eE : Expr OpP Γ (.base .ct))
    (recE : Expr OpP Γ (.opt (PrngRecTy ℓ Pt)))
    {Bh Brs Bhdr Be : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => hsIn hv) Bh)
    (hrs : SOKP P (lEP rsE) (fun ρ rsv => prngRsvOK k rsv ∧
      rsv = (compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) rsE).eval ρ) Brs)
    (hhdr : SOKP P (lEP hdrE) (fun _ (hd : ℕ × Option Pt) => hd.1 ≤ k + 1 ∧ optPtBitsLe 512 hd.2) Bhdr)
    (he : SOKP P (lEP eE) (fun _ (ev : (lctT (ℓ := ℓ) (Pt := Pt)).denote) => ev.2.1.1.length ≤ prngWLen ℓ n) Be) :
    SessOK (t := mapTy (fSortCKA ℓ Pt)
        ((.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) (PbaHsTy ℓ Pt)) :
          Ty (Fig8CkaSig ℓ Pt)))
      w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (lCP (prngBucketAuthFsRecvC (prngBmax q) hE ctxE pE tE rsE hdrE eE recE :
        Comp _ (PrngShallowIface ℓ Pt) _
          (.prod (.opt (.opt (.prod (.base .rs) (.prod .nat (.base .msg))))) (PbaHsTy ℓ Pt))))
      (fun ρh y => hsIn y.2 ∧
        ∀ inner v' idx mOut, y.1 = some inner → inner = some (v', idx, mOut) →
          prngRsvOK (k + 1) v' ∧
          prngRsvCost v' ≤
            prngRsvCost ((compilePureAuxExpr (prngMB ℓ Pt C Dh encPt encT idOf lam (prngBmax q)) rsE).eval ρh) +
              maxForwardJumps ∧
          prngRrMsgOK q ℓ n (idx, mOut))
      (Bh + Brs + Bhdr + Be + prngFsRecvBudget ℓ n) :=
  (sessOK_of_spec ((callPrngHook prngBucketAuthFsRecvC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (prngBmax q) (sessOK_to_spec hh) (sessOK_to_spec hrs) (sessOK_to_spec hhdr) (sessOK_to_spec he)
    (fsRecvOp_ok hWin hℓ hW hLawfulPt hPt C K Dh encPt encT decT idOf lam)
    (fun _ _ _ _ _ ⟨hrs1, _⟩ hhdr' he' => fsRecvPre_of hWin hW hk hrs1 hhdr' he'))).conseq
    (fun _ h => h)
    (fun _ y _ ⟨_, _, _, _, _, ⟨hrs1, hrsEq⟩, _, he', hh', hpost, hyEq⟩ => by
      subst hyEq; refine ⟨hh', fun inner v' idx mOut h1 h2 => ?_⟩
      injection h1 with h1; subst h1; rw [← hrsEq]; exact fsRecvPost_to hrs1 he' hpost h2)
    le_rfl

/-- **Hook 3/10 (`#45`, `prngBucketAuthCommitC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthCommitC_sessOK_prngQC {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (oldE newE : Expr OpP Γ (PrngVpTy ℓ Pt))
    {Bh Bnew : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => pbaHsOK (k + 1) hv) Bh)
    (hnew : SOKP P (lEP newE) (fun _ nv => VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
      0 maxForwardJumps 512 (k + 1) nv) Bnew) :
    SOKP P (lCP (prngBucketAuthCommitC hE ctxE pE oldE newE))
      (fun _ y => pbaHsOK (k + 1) y.2 ∧
        ∀ new', y.1 = some new' → VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
          0 maxForwardJumps 512 (k + 1) new')
      (Bh + Bnew) :=
  (sessOK_of_spec ((callPrngHook prngBucketAuthCommitC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (sessOK_to_spec hh) (sessOK_to_spec hnew))).conseq (fun _ h => h)
    (fun _ y _ ⟨vp, _, hvp, hh', hyEq⟩ => by
      subst hyEq; exact ⟨hh', fun new' hEq => by injection hEq with hEq; exact hEq ▸ hvp⟩)
    le_rfl

/-- **Hook 4/10 (`#45`, `isHonestHdrPRNGBucketE`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem isHonestHdrPRNGBucketE_sessOK_prngQC {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (hdrE : Expr OpP Γ (PrngHdrTy ℓ Pt))
    {Bh Bhdr : ℕ}
    (hh : SOKP P (lEP hE) (fun _ _ => True) Bh)
    (hhdr : SOKP P (lEP hdrE) (fun _ _ => True) Bhdr) :
    SOKP P (lEP (isHonestHdrPRNGBucketE hE hdrE)) (fun _ _ => True) (Bh + Bhdr + 3250000) :=
  sessOK_of_spec ((callPrngHook isHonestHdrPRNGBucketE_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (sessOK_to_spec hh) (sessOK_to_spec hhdr) (pOp ckaOp_eqT_sessOK_prngQC))

/-- **Hook 5/10 (`#45`, `prngBucketAuthForgedHdrRevealC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthForgedHdrRevealC_sessOK_prngQC {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    (tL : Option ℕ) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (vpE : Expr OpP Γ (PrngVpTy ℓ Pt))
    {Bh Bctx Bvp : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => pbaHsOK k hv) Bh)
    (hctx : SOKP P (lEP ctxE) (fun _ _ => True) Bctx)
    (hvp : SOKP P (lEP vpE) (fun _ v => VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
      0 maxForwardJumps 512 k v) Bvp) :
    SOKP P (lCP (prngBucketAuthForgedHdrRevealC tL hE ctxE pE vpE))
      (fun _ y => pbaHsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → prngPsOK q st) (Bh + Bctx + Bvp) :=
  (sessOK_of_spec ((callPrngHook prngBucketAuthForgedHdrRevealC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    tL htH (sessOK_to_spec hh) (sessOK_to_spec hctx) (sessOK_to_spec hvp))).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, hh', hvp', hy2, hst⟩ =>
      ⟨by rw [hy2]; exact pbaInvMono.hs_mono (Nat.le_succ k) hh',
       fun _ h1 => by obtain ⟨_, rfl⟩ := hst _ h1; exact psOK_of_vpInv hk hvp'⟩)
    le_rfl

/-- **Hook 6/10 (`#45`, `prngBucketAuthRevealC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthRevealC_sessOK_prngQC {ℓ w q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    (tL : Option ℕ) (htL : ∀ m, tL = some m → Fits w m) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (vpE : Expr OpP Γ (PrngVpTy ℓ Pt))
    {Bh Bctx Bvp : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => pbaHsOK k hv) Bh)
    (hctx : SOKP P (lEP ctxE) (fun _ _ => True) Bctx)
    (hvp : SOKP P (lEP vpE) (fun _ v => VpInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
      0 maxForwardJumps 512 k v) Bvp) :
    SOKP P (lCP (prngBucketAuthRevealC tL hE ctxE pE vpE))
      (fun _ y => pbaHsOK (k + 1) y.2 ∧ ∀ st, y.1 = some st → prngPsOK q st)
      (Bh + Bctx + Bvp + 800000) :=
  (sessOK_of_spec ((callPrngHook prngBucketAuthRevealC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    tL htL htH (sessOK_to_spec hh) (sessOK_to_spec hctx) (sessOK_to_spec hvp)
    (pOp prngQuery_corr_sessOK_prngQC))).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, _, hh', hvp', hy21, hst⟩ =>
      ⟨fun j => by rw [hy21]; exact le_trans (hh' j) (Nat.le_succ _),
       fun _ h1 => by obtain ⟨_, rfl⟩ := hst _ h1; exact psOK_of_vpInv hk hvp'⟩)
    le_rfl

/-- **Hook 7/10 (`#45`, `prngBucketAuthMainStartRecvC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthMainStartRecvC_sessOK_prngQC {ℓ w qep' q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (tL : Option ℕ) (hqep1 : Fits w (qep' + 1))
    (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + 3)) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (γE : Expr OpP Γ (.base .γ))
    (σvE : Expr OpP Γ (.opt (.base .sig))) (tnE : Expr OpP Γ (.base .t))
    {Bh Bt Bγ Btn : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => pbaHsOK k hv) Bh)
    (ht : SOKP P (lEP tE) (fun _ tv => tv ≤ k + 1) Bt)
    (hγ : SOKP P (lEP γE) (fun _ _ => True) Bγ)
    (htn : SOKP P (lEP tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) Btn) :
    SessOK (t := mapTy (fSortCKA ℓ Pt)
        ((.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs))))) (PbaHsTy ℓ Pt)) :
          Ty (Fig8CkaSig ℓ Pt)))
      w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (lCP (prngBucketAuthMainStartRecvC 1 qep' tL hE ctxE pE tE γE σvE tnE :
        Comp _ (PrngShallowIface ℓ Pt) _
          (.prod (.opt (.opt (.prod (.base .γ) (.prod (.opt (.base .sig)) (.base .rs))))) (PbaHsTy ℓ Pt))))
      (fun _ y => pbaHsOK k y.2 ∧
        ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) →
          True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0)
      (Bh + Bt + Bγ + Btn + 7000000) := by
  have hΔ : Fits w (2 + 1) := fits_small_of_hw64 hWin.1 (by norm_num)
  exact (sessOK_of_spec ((callPrngHook prngBucketAuthMainStartRecvC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    1 qep' tL hqep1 hΔ htL htH (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = [])
    (sessOK_to_spec hh) (sessOK_to_spec (ht.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (sessOK_to_spec hγ) (sessOK_to_spec (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (pOp ckaOp_eqT_sessOK_prngQC) (pOp ckaOp_ckaReceive_sessOK_prngQC)
    (pOpNoPt ckaOp_fsInitReceiver_sessOK_prngQC))).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, hh', hy2, hrs⟩ => ⟨by rw [hy2]; exact hh', fun _ _ _ _ h1 h2 =>
      let ⟨_, hrs0⟩ := hrs _ _ _ (h2 ▸ h1)
      ⟨trivial, trivial, by dsimp only [prngRsvOK]; rw [hrs0.1]; exact Nat.zero_le _,
        by dsimp only [prngRsvCost]; rw [hrs0.2]; rfl⟩⟩)
    (by omega)

/-- **Hook 8/10 (`#45`, `prngBucketAuthStartSendC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthStartSendC_sessOK_prngQC {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    (tL : Option ℕ) (t : ℕ)
    (htL : ∀ m, tL = some m → Fits w m) (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (γE : Expr OpP Γ (.base .γ))
    (σvE : Expr OpP Γ (.opt (.base .sig))) (rE : Expr OpP Γ (.opt (.base .ccoins)))
    {Bh Bctx Bt Bγ Bσv Br : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => pbaHsOK k hv) Bh)
    (hctx : SOKP P (lEP ctxE) (fun _ _ => True) Bctx)
    (ht : SOKP P (lEP tE) (fun _ tv => tv ≤ k + 1) Bt)
    (hγ : SOKP P (lEP γE) (fun _ _ => True) Bγ)
    (hσv : SOKP P (lEP σvE) (fun _ _ => True) Bσv)
    (hr : SOKP P (lEP rE) (fun _ _ => True) Br) :
    SOKP P (lCP (prngBucketAuthStartSendC (q + 1) tL t hE ctxE pE tE γE σvE rE))
      (fun _ y => pbaHsOK (k + 1) y.2 ∧
        ∀ γ' T' σ' ss, y.1 = some (γ', T', σ', ss) →
          (BitCodec.encode T').length ≤ 512 ∧ True ∧ True ∧ prngSsvOK k ss)
      (Bh + Bctx + Bt + Bγ + Bσv + Br + 3250000 * (q + 1) + 55000000) := by
  have hB := fits_prngBmax_head hWin hW
  have hB_eq := prngBmax_eq q
  have hL : Fits w (q + 1) := lt_of_le_of_lt (by omega) hB
  have hL1 : Fits w (q + 1 + 1) := lt_of_le_of_lt (by omega) hB
  exact (sessOK_of_spec ((callPrngHook prngBucketAuthStartSendC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (q + 1) tL t htL ht0 htH hL hL1 (FsInitSPost := fun _ _ s => s.2 = 0)
    (sessOK_to_spec hh) (sessOK_to_spec hctx) (sessOK_to_spec ht)
    (sessOK_to_spec hγ) (sessOK_to_spec hσv) (sessOK_to_spec hr)
    (pOp prngSamp_ccoins_sessOK_prngQC) (pOp ckaOp_ckaSend_sessOK_prngQC)
    (pOpNoPt ckaOp_fsInitSender_sessOK_prngQC) (pOp ckaOp_prngUp_sessOK_prngQC)
    (pOp prngQuery_process_sessOK_prngQC) (pOp prngQuery_challPrng_sessOK_prngQC)
    (pOp prngQuery_challPrf_sessOK_prngQC) (pOp prngQuery_corr_sessOK_prngQC)
    (pOp ckaOp_eqI_sessOK_prngQC) (pOp prngSamp_k_sessOK_prngQC)
    (fun _ h t0 _ hh' _ => lt_of_le_of_lt (by have := hh' t0; omega) hB))).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, hh', hlen, hss⟩ =>
      ⟨fun j => le_trans (hlen j) (Nat.add_le_add_right (hh' j) 1),
       fun _ T' _ _ hsome =>
        let ⟨_, hss0⟩ := hss _ _ _ _ hsome
        ⟨hPt T', trivial, trivial, by dsimp only [prngSsvOK]; rw [hss0]; exact Nat.zero_le k⟩⟩)
    (by have hrb := pbaRootBudget_le (q + 1); omega)

/-- **Hook 9/10 (`#45`, `prngBucketAuthStartRecvC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem prngBucketAuthStartRecvC_sessOK_prngQC {ℓ w n qep q qep' k : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (hk : k ≤ q)
    (tL : Option ℕ) (t : ℕ) (hqep1 : Fits w (qep' + 1))
    (htL : ∀ m, tL = some m → Fits w m ∧ Fits w (m + 3))
    (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (hE : Expr OpP Γ (PbaHsTy ℓ Pt)) (ctxE : Expr OpP Γ (cGsTy (PrngVpTy ℓ Pt)))
    (pE : Expr OpP Γ .bool) (tE : Expr OpP Γ .nat) (γE : Expr OpP Γ (.base .γ))
    (σvE : Expr OpP Γ (.opt (.base .sig))) (tnE : Expr OpP Γ (.base .t))
    {Bh Bctx Bt Bγ Bσv Btn : ℕ}
    (hh : SOKP P (lEP hE) (fun _ hv => pbaHsOK k hv) Bh)
    (hctx : SOKP P (lEP ctxE) (fun _ _ => True) Bctx)
    (ht : SOKP P (lEP tE) (fun _ tv => tv ≤ k + 1) Bt)
    (hγ : SOKP P (lEP γE) (fun _ _ => True) Bγ)
    (hσv : SOKP P (lEP σvE) (fun _ _ => True) Bσv)
    (htn : SOKP P (lEP tnE) (fun _ tnv => (BitCodec.encode tnv).length ≤ 512) Btn) :
    SOKP P (lCP (prngBucketAuthStartRecvC (q + 1) 1 qep' tL t hE ctxE pE tE γE σvE tnE))
      (fun _ y => pbaHsOK (k + 1) y.2 ∧
        ∀ inner γ' σ' rs, y.1 = some inner → inner = some (γ', σ', rs) →
          True ∧ True ∧ prngRsvOK k rs ∧ prngRsvCost rs = 0)
      (Bh + Bctx + Bt + Bγ + Bσv + Btn + 3250000 * (q + 1) + 30000000) := by
  have hB := fits_prngBmax_head hWin hW
  have hB_eq := prngBmax_eq q
  have hL : Fits w (q + 1) := lt_of_le_of_lt (by omega) hB
  have hL1 : Fits w (q + 1 + 1) := lt_of_le_of_lt (by omega) hB
  have hΔ : Fits w (2 + 1) := fits_small_of_hw64 hWin.1 (by norm_num)
  exact (sessOK_of_spec ((callPrngHook prngBucketAuthStartRecvC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (q + 1) 1 qep' tL t hqep1 hΔ htL ht0 htH hL hL1
    (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = [])
    (sessOK_to_spec hh) (sessOK_to_spec hctx) (sessOK_to_spec ht)
    (sessOK_to_spec hγ) (sessOK_to_spec hσv)
    (sessOK_to_spec (htn.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (pOp ckaOp_eqT_sessOK_prngQC) (pOp ckaOp_ckaReceive_sessOK_prngQC)
    (pOp ckaOp_prngUp_sessOK_prngQC) (pOp prngQuery_challPrf_sessOK_prngQC)
    (pOp ckaOp_eqI_sessOK_prngQC) (pOp prngSamp_k_sessOK_prngQC)
    (pOpNoPt ckaOp_fsInitReceiver_sessOK_prngQC)
    (fun _ h t0 _ hh' _ => lt_of_le_of_lt (by have := hh' t0; omega) hB))).conseq (fun _ h => h)
    (fun _ _ _ ⟨_, hh', hlen, hrs⟩ =>
      ⟨fun j => le_trans (hlen j) (Nat.add_le_add_right (hh' j) 1),
       fun _ _ _ _ h1 h2 =>
        let ⟨_, hrs0⟩ := hrs _ _ _ (h2 ▸ h1)
        ⟨trivial, trivial, by dsimp only [prngRsvOK]; rw [hrs0.1]; exact Nat.zero_le _,
          by dsimp only [prngRsvCost]; rw [hrs0.2]; rfl⟩⟩)
    (by have hsb := pbaStartRecvBranchBudget_le (q + 1); omega)

/-- **Init 10/10 (`#45`, `initPRNGBucketAuthEStateC`)** concrete `SessOK` on `prngCertAns` / `prngQC`. -/
theorem initPRNGBucketAuthEStateC_sessOK_prngQC {ℓ w n qep q qep' : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) (ht0 : Fits w t) (htH : Fits w (healEpoch tL))
    {Γ : List (Ty (Fig8CkaSig ℓ Pt))}
    {P : Env (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) → Prop}
    (bE : Expr OpP Γ .bool) {Bb : ℕ}
    (hb : SOKP P (lEP bE) (fun _ _ => True) Bb) :
    SOKP P (lCP (initPRNGBucketAuthEStateC (q + 1) tL t bE))
      (fun _ es => EsInv (fun _ _ => True) (fun _ _ => True) prngSsvOK prngRsvOK prngRsvCost
        pbaHsOK 0 maxForwardJumps qep' 0 (prngRawCap ℓ) (prngMCap ℓ) 512 (prngBmax q) es)
      (Bb + 3250000 * (q + 1) + 35000000) := by
  have hB := fits_prngBmax_head hWin hW
  have hB_eq := prngBmax_eq q
  have hL : Fits w (q + 1) := lt_of_le_of_lt (by omega) hB
  have hL1 : Fits w (q + 1 + 1) := lt_of_le_of_lt (by omega) hB
  exact (sessOK_of_spec ((callPrngHook initPRNGBucketAuthEStateC_sessOK ℓ w q Pt hWin C K Dh encPt encT decT idOf lam)
    (q + 1) tL t ht0 htH hL hL1
    (FsInitSPost := fun _ _ s => s.2 = 0) (FsInitRPost := fun _ _ s => s.2.1 = 0 ∧ s.2.2 = [])
    (sessOK_to_spec hb)
    (pOp prngSamp_kc_sessOK_prngQC) (pOp ckaOp_lamI_sessOK_prngQC)
    (pOp ckaOp_ckaInitA_sessOK_prngQC) (pOpNoPt ckaOp_ckaInitB_sessOK_prngQC)
    (pOpNoPt ckaOp_fsInitSender_sessOK_prngQC) (pOpNoPt ckaOp_fsInitReceiver_sessOK_prngQC)
    (pOp ckaOp_prngUp_sessOK_prngQC) (pOp prngQuery_process_sessOK_prngQC)
    (pOp prngQuery_challPrng_sessOK_prngQC) (pOp prngQuery_challPrf_sessOK_prngQC)
    (pOp prngQuery_corr_sessOK_prngQC) (pOp ckaOp_eqI_sessOK_prngQC)
    (pOp prngSamp_k_sessOK_prngQC))).conseq (fun _ h => h)
    (fun _ _ _ ⟨hlen, hor⟩ => ⟨initCgsInv_of_or hor, hlen⟩)
    (by have hrb := pbaRootBudget_le (q + 1); omega)

end PrngHooksAndRecvHandlers

end Computational.Proofs.WordRAM.Session.Fig8SimPrngHooks
