/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 -- proof-setup: allow-public-import

/-!
# Guarded-Support Response Bit-Length & Serializer Time Bounds for `Auth.shcr` (`PqCanonAuthShcrRespLen`)

Untrusted proof module (`Computational/Proofs/`, `std3` axioms only). Proves the `authRSer` and
`pbSer` serializer bit-length and time bounds (`≤ F.shcrTSP`, `≤ F.shcrTSO`, `≤ F.shcrTSR` where
`F := canonAuthHeadlineFuels S b n`) across `gsupp (kiPrJ w hw0) (auShcrAns w hw0)` for
`canonAuShcrR2`'s `handlePre`, `handlePost`, and `resume`, using only `ShcrStKeyBounds`,
`ShcrPauseKeyBounds`, and `RoBothAvlInv` / `ShcrFitsStInv` (zero `AuShcrHonestSt`):

1. **`ShcrRespOK` & Constructor Bridges (§1):** Specializes `AuthRespBytesLe` to
   `(29127, 932068, 932068, 932068)` on `authRdec r`, proving bit-length `≤ 25,000,000` and
   closed-form fuel domination `≤ F.shcrTSP`, `≤ F.shcrTSO`, `≤ F.shcrTSR`.
2. **Per-Arm Guarded-Support Response Bounds (§2):** Walks all 12 `dispatchAuthQ` arms (both online
   kind `0` and offline kind `1` `.roQuery`/`.roRootQuery` AVL shadow arms) plus `shcrResumeKC`
   via `InGsuppL` / `InGsuppShcr`.
3. **Phase-Level & Public Serializer Closers (§3):** Exports `auShcr_resp_tS_pre` (plus `_kind0`
   and `_kind1`), `auShcr_ch_tS_pre`, `auShcr_resp_tS_post` (plus `_kind0` and `_kind1`), and
   `auShcr_resp_tS_res`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRespLen

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr GameCodec Iface PB TwoStageCostedReduction Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec authRT authRdec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security (authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy authStateTy handshakeHdrTy
  preKeyBundleTy preKeyMsgTy principalEntryTy sessionIdTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext FinTy RS SCS aBundle aCorr aInitPrin
  aNone aPk aRecvHonest aRecvUnfresh aSendFresh aSendUnfresh bindV buIkB buMk buOpkB buPqspkB
  buPqspkId buSpkB buSpkId buildSecretsE caseOptV checkSigsHC corruptB eAny eCaseOpt eMap
  findHonestC firstMsgADE genOpkB genSpkB getDBytes hdEkAPk hdIkAPk hdKemCt hdMk hdPqspkId hdSpkId
  hkdfOrRoC kyberCheckE letV nat3Eq natEq oeUpd optFst optSnd pauseTy pdBu pdM0 pdM1 pdSid pdUI
  peCorrupted peIkAPk peSecIKA0 pmAeadCt pmEphAPk pmHdr pmPqMsg preCheckHC recvQTy registerB
  rootRoC rs sbPqspkPk sbPqspkSk sbSpkPk sbSpkSk scBase scCnt scRR scTPk scTSk scUpd seMk
  sendGuardE sendQTy shcrFinC shcrGenSpkB shcrStTy stKyb stOpks stPrin stRoot stSess stSpks stUpd
  stUsedN stUsedO stUsedS tryPauseC v)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim embedCtx embedTy mapExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aNoneAtomicE aRootKdfAtomicE authBaseShadowStTy authQueryAtomicTy authRecvQAtomicTy
  authRespAtomicTy authSendQAtomicTy baseRoCacheE baseRootRoCacheE corruptKB genOpkKB
  initPrin1KeyFuelB initPrin1KeyKB liftExpr1 registerKB roBaseShadowArmC roBothAvlTy
  roRootBaseShadowArmC roRootShadowStepC roShadowStepC wk1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (liftAuthPrim1
  recvKB recvTailKC shcrAcceptKB shcrAuth1KeyKindProgH shcrBaseArmC shcrFinishSendKC
  shcrKindChDoneC shcrKindFinishC shcrKindHandlePostC shcrKindHandlePreC shcrKindInitC
  shcrKindResumeC shcrResumeKC shcrSendKC syncShcrShadowRespC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPrimC
  canonAuthPrimR2 mapQueryComp mapQueryRed2 tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre (AuthRespBytesLe
  authResponse_encode_length_le canonAuShcr_chPre_bits_le_encQ canonAuShcr_noDhSecrets_handlePost
  canonAuShcr_noDhSecrets_handlePre canonAuShcr_noDhSecrets_resume)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs (pbSer_pre_time_le
  shcr_authRSer_pre_tS_le shcr_authRSer_tS_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (InGsuppL ShcrBaseKeyBounds
  ShcrPauseKeyBounds ShcrStKeyBounds ansG envConsL eval_buildSecretsE_len_le eval_mapExpr_eCaseOpt
  eval_mapExpr_fst eval_mapExpr_none eval_mapExpr_pair eval_mapExpr_snd eval_mapExpr_some
  eval_mapExpr_v_step eval_mapExpr_v_vz eval_mapExpr_var_vs eval_mapExpr_var_vz
  gsupp_hkdfOrRoC_true gsupp_q_aeadDec_len
  gsupp_q_aeadEnc_len gsupp_q_chainKdfNext_len gsupp_q_kemDecaps_len gsupp_q_kemEncaps_len
  gsupp_q_kemKeyGen_len gsupp_q_sigSign1569_len gsupp_q_sigSign33_len gsupp_q_spqrInitSend_len
  gsupp_q_x25519Base_len gsupp_q_x25519_len gsupp_sampleBytes32_len gsupp_sampleDrKey96_len
  inGsuppL_bind inGsuppL_caseOpt inGsuppL_ite inGsuppL_letV inGsuppL_letV' inGsuppL_ret lIface lOps
  lSig mapExpr_eFind_mem mem_gsupp_trL_letV mem_gsupp_trL_caseOpt mem_gsupp_trL_ret pauseValTy
  shcrValTy stValTy trL trShcr transport_prop)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid (ShcrFinishSendRespSpec
  gsupp_preCheckHC_some gsupp_shcrFinishSendKC_resp_spec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 (InGsuppShcr ShcrRecvRespSpec
  gsupp_dispatchAuthQ gsupp_liftAuthPrim1 gsupp_recvTailKC_resp_spec inGsuppShcr_bind
  inGsuppShcr_caseOpt inGsuppShcr_ret)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase (ShcrFitsStInv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (auShcrAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampIn2 clampPhase3 needsClamp reSampC_clampPhase3 renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv avlSearchB192C_gsupp_inv avlSearchPair32C_gsupp_inv)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authRSer pbSer)

/-! ## 1. Per-Tag Byte Ceilings, `ShcrRespOK`, & Fuel Closure -/

/-- Canonical per-tag bit-cap schedule `auAuthPrimCapG authAnsCap` (`authAnsCap = 2 ^ 23`). -/
abbrev shcrCapG : AuthPTag → ℕ := auAuthPrimCapG authAnsCap

private theorem mem_gsupp_ansG_of_auShcrAns {w : ℕ} (hw0 : 0 < w) {α : Type} {x : α}
    {oa : OracleComp (unifSpec + wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))) α}
    (h : x ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0) oa) :
    x ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 shcrCapG) oa := h

private theorem capG_xb_14563 : shcrCapG (.inl .x25519Base) / 9 ≤ 14563 := by decide
private theorem capG_sign_29127 : shcrCapG (.inl (.sigSign 1569)) / 9 ≤ 29127 := by decide
private theorem capG_next_29127 : shcrCapG (.inr .chainKdfNext) / 9 ≤ 29127 := by decide
private theorem capG_kg_29127 : shcrCapG (.inl .kemKeyGen) / 9 ≤ 29127 := by decide
private theorem capG_encaps_29127 : shcrCapG (.inl .kemEncaps) / 9 ≤ 29127 := by decide
private theorem capG_spqrSend_932068 : shcrCapG (.inr (.spqrInitSend 32 8192)) / 9 ≤ 932068 := by
  decide
private theorem capG_aeadEnc_932068 : shcrCapG (.inr (.aeadEnc 8318 4096 8184)) / 9 ≤ 932068 := by
  decide
private theorem capG_aeadDec_932068 : shcrCapG (.inr (.aeadDec 8318 8192 32)) / 9 ≤ 932068 := by
  decide

/-- Concrete `AuthRespBytesLe` specialization for `canonAuShcrR2` under `auShcrAns w hw0`:
all fixed keys/signatures/KEM outputs have byte length `≤ 29,127`, and SPQR/AEAD payloads have byte
length `≤ 932,068` (`authAnsCap / 9 = 932,067`). -/
@[expose] def ShcrRespOK (r : authRT.denote) : Prop :=
  AuthRespBytesLe 29127 932068 932068 932068 (authRdec r)

/-- Tight `AuthRespBytesLe 32 0 0 0` specialization for offline kind-1 (`.roQuery` / `.roRootQuery`)
responses (`DrKeyBytes32` / `Pair32Bytes32`, `81 * 32 + 128 = 2720 ≤ 3000` bits). -/
@[expose] def ShcrRespKind1OK (r : authRT.denote) : Prop :=
  AuthRespBytesLe 32 0 0 0 (authRdec r)

theorem shcrRespOK_encode_le {S : Setup} (t : AuthQuery S) {r : (authCodec S).R.denote}
    (hr : ShcrRespOK r) :
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 25000000 := by
  have h0 := authResponse_encode_length_le hr
  have h1 : 81 * 29127 + 9 * max (932068 + 932068) 932068 + 128 ≤ 25000000 := by decide
  exact le_trans h0 h1

theorem shcrRespKind1OK_encode_le {S : Setup} (t : AuthQuery S) {r : (authCodec S).R.denote}
    (hr : ShcrRespKind1OK r) :
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 3000 := by
  have h0 := authResponse_encode_length_le hr
  have h1 : 81 * 32 + 9 * max (0 + 0) 0 + 128 ≤ 3000 := by decide
  exact le_trans h0 h1

private theorem shcrTSP_ge_bound (S : Setup) (b : QueryBudget) (n : ℕ) :
    64 * 25000000 + 5030 ≤ (canonAuthHeadlineFuels S b n).shcrTSP := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

private theorem shcrTSO_ge_bound (S : Setup) (b : QueryBudget) (n : ℕ) :
    64 * 25000000 + 5010 ≤ (canonAuthHeadlineFuels S b n).shcrTSO := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

private theorem respOK_aNone {Γ : List (Ty lSig)} (ρ : Env (embedCtx Γ)) :
    ShcrRespOK ((mapExpr (aNone (Γ := Γ))).eval ρ) := trivial

private theorem respOK_aNoneAtomic {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    ShcrRespOK ((aNoneAtomicE (Γ := Γ)).eval ρ) := trivial

private theorem respOK_aRecvHonest {Γ : List (Ty lSig)} (ρ : Env (embedCtx Γ)) :
    ShcrRespOK ((mapExpr (aRecvHonest (Γ := Γ))).eval ρ) := trivial

private theorem respOK_aInitPrin {Γ : List (Ty lSig)} (e1 e2 : Expr lOps Γ (B 32))
    (ρ : Env (embedCtx Γ))
    (h1 : ((mapExpr e1).eval ρ).length ≤ 29127)
    (h2 : ((mapExpr e2).eval ρ).length ≤ 29127) :
    ShcrRespOK ((mapExpr (aInitPrin e1 e2)).eval ρ) :=
  ⟨h1, h2⟩

private theorem respOK_aPk {Γ : List (Ty lSig)} (epk : Expr lOps Γ (B 32))
    (ρ : Env (embedCtx Γ)) (hpk : ((mapExpr epk).eval ρ).length ≤ 29127) :
    ShcrRespOK ((mapExpr (aPk epk)).eval ρ) :=
  hpk

private theorem respOK_aCorr {Γ : List (Ty lSig)} (e1 e2 : Expr lOps Γ (B 32))
    (ρ : Env (embedCtx Γ))
    (h1 : ((mapExpr e1).eval ρ).length ≤ 29127)
    (h2 : ((mapExpr e2).eval ρ).length ≤ 29127) :
    ShcrRespOK ((mapExpr (aCorr e1 e2)).eval ρ) :=
  ⟨h1, h2⟩

private theorem respOK_aBundle_buMk {Γ : List (Ty lSig)}
    (ik : Expr lOps Γ (B 32)) (spkId : Expr lOps Γ .u32)
    (spk : Expr lOps Γ (B 32)) (spkSig : Expr lOps Γ (B 64))
    (pqspkId : Expr lOps Γ .u32) (pqspk : Expr lOps Γ (B 1568))
    (pqspkSig : Expr lOps Γ (B 64)) (ρ : Env (embedCtx Γ))
    (hik : ((mapExpr ik).eval ρ).length ≤ 29127)
    (hspk : ((mapExpr spk).eval ρ).length ≤ 29127)
    (hssig : ((mapExpr spkSig).eval ρ).length ≤ 29127)
    (hpq : ((mapExpr pqspk).eval ρ).length ≤ 29127)
    (hpqsig : ((mapExpr pqspkSig).eval ρ).length ≤ 29127) :
    ShcrRespOK ((mapExpr (aBundle (buMk ik spkId spk spkSig .none pqspkId pqspk pqspkSig))).eval ρ) := by
  refine ⟨hik, hspk, hssig, ?_, hpq, hpqsig⟩
  intro _ h
  cases h

private theorem respOK_aSendFresh {Γ : List (Ty lSig)} (em : Expr lOps Γ preKeyMsgTy)
    (ρ : Env (embedCtx Γ))
    (hm : let m := (mapExpr em).eval ρ
          m.1.1.length ≤ 29127 ∧ m.1.2.1.length ≤ 29127 ∧
          m.1.2.2.2.2.2.length ≤ 29127 ∧ m.2.1.length ≤ 29127 ∧
          m.2.2.1.length ≤ 932068 ∧ m.2.2.2.length ≤ 932068) :
    ShcrRespOK ((mapExpr (aSendFresh em)).eval ρ) :=
  hm

private theorem respOK_aSendUnfresh {Γ : List (Ty lSig)}
    (edk : Expr lOps Γ _root_.SignalPqxdh.Security.ReductionDsl.drKeyTy)
    (erk eck : Expr lOps Γ (B 32)) (em : Expr lOps Γ preKeyMsgTy)
    (ρ : Env (embedCtx Γ))
    (hdk : let dk := (mapExpr edk).eval ρ
           dk.1.length ≤ 29127 ∧ dk.2.1.length ≤ 29127 ∧ dk.2.2.length ≤ 29127)
    (hrk : ((mapExpr erk).eval ρ).length ≤ 29127)
    (hck : ((mapExpr eck).eval ρ).length ≤ 29127)
    (hm : let m := (mapExpr em).eval ρ
          m.1.1.length ≤ 29127 ∧ m.1.2.1.length ≤ 29127 ∧
          m.1.2.2.2.2.2.length ≤ 29127 ∧ m.2.1.length ≤ 29127 ∧
          m.2.2.1.length ≤ 932068 ∧ m.2.2.2.length ≤ 932068) :
    ShcrRespOK ((mapExpr (aSendUnfresh edk erk eck em)).eval ρ) :=
  ⟨hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1,
    hm.2.2.2.2.2⟩

private theorem respOK_aRecvUnfresh {Γ : List (Ty lSig)}
    (edk : Expr lOps Γ _root_.SignalPqxdh.Security.ReductionDsl.drKeyTy)
    (erk eck : Expr lOps Γ (B 32)) (ept : Expr lOps Γ (B authMaxWireLen))
    (ρ : Env (embedCtx Γ))
    (hdk : let dk := (mapExpr edk).eval ρ
           dk.1.length ≤ 29127 ∧ dk.2.1.length ≤ 29127 ∧ dk.2.2.length ≤ 29127)
    (hrk : ((mapExpr erk).eval ρ).length ≤ 29127)
    (hck : ((mapExpr eck).eval ρ).length ≤ 29127)
    (hpt : ((mapExpr ept).eval ρ).length ≤ 932068) :
    ShcrRespOK ((mapExpr (aRecvUnfresh edk erk eck ept)).eval ρ) :=
  ⟨hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hpt⟩

private theorem respOK_aDrKeyAtomic {Γ : List (Ty pqAtomicSig)}
    (edk : Expr pqAtomicOps Γ (_root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty)))
    (ρ : Env Γ) (hdk : DrKeyBytes32 (edk.eval ρ)) :
    ShcrRespKind1OK ((aDrKeyAtomicE edk).eval ρ) := by
  have heq : (aDrKeyAtomicE edk).eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (edk.eval ρ)))))))))) := by
    dsimp only [aDrKeyAtomicE, liftExpr1, Expr.eval]
    rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval _ _
      (.cons (edk.eval ρ) .nil) _ (fun v => by cases v with | zero => rfl | succ w => nomatch w)]
    rfl
  rw [heq]
  exact ⟨hdk.1, hdk.2.1, hdk.2.2⟩

private theorem respOK_aRootKdfAtomic {Γ : List (Ty pqAtomicSig)}
    (ekp : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (ρ : Env Γ) (hkp : Pair32Bytes32 (ekp.eval ρ)) :
    ShcrRespKind1OK ((aRootKdfAtomicE ekp).eval ρ) := by
  have heq : (aRootKdfAtomicE ekp).eval ρ =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ekp.eval ρ))))))))))) := by
    dsimp only [aRootKdfAtomicE, liftExpr1, Expr.eval]
    rw [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename_eval _ _
      (.cons (ekp.eval ρ) .nil) _ (fun v => by cases v with | zero => rfl | succ w => nomatch w)]
    rfl
  rw [heq]
  exact ⟨hkp.1, hkp.2⟩

/-! ## 2. Per-Arm Guarded-Support `ShcrRespOK` Lemmas -/

macro "shcr_eval_exact " h:term : tactic => `(tactic| (
  simp only [eval_mapExpr_v_step, eval_mapExpr_v_vz, eval_mapExpr_fst, eval_mapExpr_snd,
    eval_mapExpr_var_vs, eval_mapExpr_var_vz]
  exact $h))

private theorem inGsuppL_congr {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty lSig)} {t : Ty lSig} {c1 c2 : Comp lOps lIface Γ t}
    (heq : c1 = c2) {ρ : Env (embedCtx Γ)} {y : (embedTy t).denote}
    (h : InGsuppL hw0 shcrCapG c1 ρ y) : InGsuppL hw0 shcrCapG c2 ρ y := by
  cases heq; exact h

private theorem step_letV {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty lSig)} {a b : Ty lSig} {e : Expr lOps Γ a}
    {k : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote}
    (h : InGsuppL hw0 shcrCapG (letV e k) ρ out) :
    ∃ x, x = (mapExpr e).eval ρ ∧ InGsuppL hw0 shcrCapG (k .vz) (envConsL x ρ) out :=
  inGsuppL_letV' hw0 shcrCapG e (k .vz) ρ h

private theorem step_bindV {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty lSig)} {a b : Ty lSig} {c : Comp lOps lIface Γ a}
    {k : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote}
    (h : InGsuppL hw0 shcrCapG (bindV c k) ρ out) :
    ∃ x, InGsuppL hw0 shcrCapG c ρ x ∧ InGsuppL hw0 shcrCapG (k .vz) (envConsL x ρ) out :=
  inGsuppL_bind hw0 shcrCapG c (k .vz) ρ h

private theorem step_caseOptV {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty lSig)} {a b : Ty lSig} {e : Expr lOps Γ (.opt a)}
    {kn : Comp lOps lIface Γ b}
    {ks : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote}
    (h : InGsuppL hw0 shcrCapG (caseOptV e kn ks) ρ out) :
    ((mapExpr e).eval ρ = none ∧ InGsuppL hw0 shcrCapG kn ρ out) ∨
    ∃ v, (mapExpr e).eval ρ = some v ∧ InGsuppL hw0 shcrCapG (ks .vz) (envConsL v ρ) out :=
  inGsuppL_caseOpt hw0 shcrCapG e kn (ks .vz) ρ h

private theorem gsupp_initPrin1KeyFuelB_resp {w : ℕ} (hw0 : 0 < w) (K : ℕ)
    {Γ₁ Γ₂ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 shcrCapG (initPrin1KeyFuelB K st u) ρ out) :
    ShcrRespOK out.1 := by
  unfold initPrin1KeyFuelB bindV at hout
  dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ ρ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]; exact respOK_aNone ρ
  · obtain ⟨s0, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
    obtain ⟨ik, hik, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
    have hikL : ik.length ≤ 29127 :=
      (gsupp_q_x25519Base_len hw0 shcrCapG _ _ hik.mem).trans (capG_xb_14563.trans (by decide))
    have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]
    refine respOK_aInitPrin _ _ _ ?_ ?_
    · simpa only [eval_mapExpr_v_vz] using hikL
    · simpa only [eval_mapExpr_v_vz] using hikL

private theorem gsupp_corruptB_resp {w : ℕ} (hw0 : 0 < w) (K : ℕ)
    {Γ₁ Γ₂ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : ℕ}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 shcrCapG (corruptB K st u) ρ out) :
    ShcrRespOK out.1 := by
  unfold corruptB caseOptV at hout
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ ρ hout with ⟨_, hnone⟩ | ⟨eVal, heVal, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]; exact respOK_aNone ρ
  · have heMem := mapExpr_eFind_mem _ _ _ ρ heVal
    simp only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd] at heMem
    have heOk := hst.prin_ok eVal heMem
    have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]
    refine respOK_aCorr _ _ _ ?_ ?_
    · exact (by simpa only [peSecIKA0, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_vz]
        using heOk.1 : _ ≤ 32).trans (by decide)
    · exact (by simpa only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.peSecIKAsign,
        eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_vz]
        using heOk.2.2.1 : _ ≤ 32).trans (by decide)

private theorem gsupp_genOpkB_resp {w : ℕ} (hw0 : 0 < w) (K : ℕ)
    {Γ₁ Γ₂ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 shcrCapG (genOpkB K st x) ρ out) :
    ShcrRespOK out.1 := by
  unfold genOpkB bindV at hout
  dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ ρ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]; exact respOK_aNone ρ
  · obtain ⟨sk, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
    obtain ⟨pk, hpk, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
    have hpkL : pk.length ≤ 29127 :=
      (gsupp_q_x25519Base_len hw0 shcrCapG _ _ hpk.mem).trans (capG_xb_14563.trans (by decide))
    have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]
    refine respOK_aPk _ _ ?_
    simpa only [eval_mapExpr_v_vz] using hpkL

private theorem gsupp_registerB_resp {w : ℕ} (hw0 : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) (sk : Var Γ₂ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ)) {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 shcrCapG (registerB st sk) ρ out) :
    ShcrRespOK out.1 := by
  unfold registerB bindV at hout
  dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ ρ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]; exact respOK_aNone ρ
  · obtain ⟨pk, hpk, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
    have hpkL : pk.length ≤ 29127 :=
      (gsupp_q_x25519Base_len hw0 shcrCapG _ _ hpk.mem).trans (capG_xb_14563.trans (by decide))
    obtain ⟨p8, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
    have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
    simp only [rs, eval_mapExpr_pair] at heq
    rw [heq]
    refine respOK_aPk _ _ ?_
    simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hpkL

private theorem gsupp_genSpkB_resp {w : ℕ} (hw0 : 0 < w) (K : ℕ)
    {Γ₁ Γ₂ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : ℕ}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hEc : L_ecPk ≤ 29127) {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 shcrCapG (genSpkB K st x) ρ out) :
    ShcrRespOK out.1 := by
  unfold genSpkB bindV caseOptV at hout
  dsimp only [Comp.iteC] at hout
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ ρ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone ρ
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ ρ hout with ⟨_, hnone⟩ | ⟨uE, huE, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone ρ
  have huEmem := mapExpr_eFind_mem _ _ _ ρ huE
  simp only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd] at huEmem
  have huPk : uE.2.2.1.length ≤ 29127 := (hst.prin_ok uE huEmem).2.1.trans hEc
  obtain ⟨spkSk, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  obtain ⟨spkPk, hpk, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  have hpkL : spkPk.length ≤ 29127 :=
    (gsupp_q_x25519Base_len hw0 shcrCapG _ _ hpk.mem).trans (capG_xb_14563.trans (by decide))
  obtain ⟨r1, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  obtain ⟨sig1, hsig1, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  have hsig1L : sig1.length ≤ 29127 :=
    (gsupp_q_sigSign33_len hw0 shcrCapG _ _ hsig1.mem).trans capG_sign_29127
  obtain ⟨seed, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  obtain ⟨kp, hkp, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  have hkpL : kp.1.length ≤ 29127 :=
    (gsupp_q_kemKeyGen_len hw0 shcrCapG _ _ hkp.mem).1.trans capG_kg_29127
  obtain ⟨r2, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  obtain ⟨sig2, hsig2, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  have hsig2L : sig2.length ≤ 29127 :=
    (gsupp_q_sigSign1569_len hw0 shcrCapG _ _ hsig2.mem).trans capG_sign_29127
  have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
  simp only [rs, eval_mapExpr_pair] at heq
  rw [heq]
  refine respOK_aBundle_buMk _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · simpa only [peIkAPk, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step,
      eval_mapExpr_v_vz] using huPk
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hpkL
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hsig1L
  · simpa only [eval_mapExpr_fst, eval_mapExpr_v_step, eval_mapExpr_v_vz] using hkpL
  · simpa only [eval_mapExpr_v_vz] using hsig2L

private theorem gsupp_onBase_resp {w : ℕ} (hw0 : 0 < w)
    {Γ₁ Δ : List (Ty lSig)} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp lOps lIface (authStateTy :: Δ) RS)
    (ρ : Env (embedCtx Δ))
    (hbr : ∀ rsOut,
      InGsuppL hw0 shcrCapG (br .vz) (envConsL ((mapExpr (v s)).eval ρ).1 ρ) rsOut →
      ShcrRespOK rsOut.1)
    {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 shcrCapG (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.onBase s br) ρ out) :
    ShcrRespOK out.1 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.onBase bindV letV at hout
  obtain ⟨r, hr, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ ρ hout
  have hr' := inGsuppL_letV hw0 shcrCapG _ _ ρ hr
  have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
  simp only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_vz] at heq
  rw [heq]; exact hbr r hr'

private theorem gsupp_shcrGenSpkB_resp {w : ℕ} (hw0 : 0 < w) (S : Setup) (K : ℕ)
    {Γ₁ Γ₂ Δ : List (Ty lSig)} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hEc : L_ecPk ≤ 29127) (hKemPk : L_kemPk ≤ 29127) {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 shcrCapG (shcrGenSpkB S K s x) ρ out) :
    ShcrRespOK out.1 := by
  unfold shcrGenSpkB caseOptV bindV at hout
  dsimp only [Comp.iteC] at hout
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ ρ hout with ⟨_, hnone⟩ | ⟨bPair, _, hout⟩
  · exact gsupp_onBase_resp hw0 s (fun g => genSpkB K g x) ρ
      (fun rsOut hrs => gsupp_genSpkB_resp hw0 K _ _ _
        (by simpa only [eval_mapExpr_v_vz] using hs.base_ok) hEc hrs) hnone
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ _ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · exact gsupp_onBase_resp hw0 s (fun g => genSpkB K g x) (envConsL bPair ρ)
      (fun rsOut hrs => gsupp_genSpkB_resp hw0 K _ _ _
        (by simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hs.base_ok) hEc hrs) htrue
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ _ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ _ hout with ⟨_, hnone⟩ | ⟨uE, huE, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    simp only [eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
  have huEmem := mapExpr_eFind_mem _ _ _ _ huE
  simp only [stPrin, scBase, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at huEmem
  have huPk : uE.2.2.1.length ≤ 29127 := (hs.base_ok.prin_ok uE huEmem).2.1.trans hEc
  obtain ⟨spkSk, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  obtain ⟨spkPk, hpk, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  have hpkL : spkPk.length ≤ 29127 :=
    (gsupp_q_x25519Base_len hw0 shcrCapG _ _ hpk.mem).trans (capG_xb_14563.trans (by decide))
  obtain ⟨r1, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  obtain ⟨sig1, hsig1, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  have hsig1L : sig1.length ≤ 29127 :=
    (gsupp_q_sigSign33_len hw0 shcrCapG _ _ hsig1.mem).trans capG_sign_29127
  obtain ⟨r2, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  obtain ⟨sig2, hsig2, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  have hsig2L : sig2.length ≤ 29127 :=
    (gsupp_q_sigSign1569_len hw0 shcrCapG _ _ hsig2.mem).trans capG_sign_29127
  have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
  simp only [eval_mapExpr_pair] at heq
  rw [heq]
  refine respOK_aBundle_buMk _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · simpa only [peIkAPk, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step,
      eval_mapExpr_v_vz] using huPk
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hpkL
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hsig1L
  · simpa only [scTPk, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step]
      using hs.tpk_ok.trans hKemPk
  · simpa only [eval_mapExpr_v_vz] using hsig2L

private theorem gsupp_shcrBaseArmC_resp {w : ℕ} (hw0 : 0 < w) (S : Setup) {arg : Ty lSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty lSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authStateTy → Var Γ₂ arg → Comp lOps lIface Δ RS)
    {Γ : List (Ty pqAtomicSig)} (x : (embedTy arg).denote)
    (sr : (Ty.prod (embedTy shcrStTy) roBothAvlTy).denote) (ρ : Env Γ)
    (hstep : ∀ rsOut,
      InGsuppL hw0 shcrCapG
        (step (Γ₁ := [authStateTy, .prod authStateTy arg])
          (Γ₂ := [arg, authStateTy, .prod authStateTy arg]) .vz .vz)
        (envConsL (a := arg) x
          (envConsL (a := authStateTy) sr.1.1
            (envConsL (a := .prod authStateTy arg) (Γ := []) (sr.1.1, x) .nil))) rsOut →
      ShcrRespOK rsOut.1)
    {out : (Ty.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy)).denote}
    (hout : InGsuppShcr hw0 shcrCapG (shcrBaseArmC S step) (.cons x (.cons sr ρ)) out) :
    ShcrRespOK out.1 := by
  unfold shcrBaseArmC at hout
  obtain ⟨rsOut, hrs0, hret⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hout
  have hret' := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hret)
  dsimp only [Expr.eval, Env.get, Expr.v0] at hret'
  rw [hret']
  exact hstep rsOut (inGsuppL_letV hw0 shcrCapG _ _ _
    (inGsuppL_letV hw0 shcrCapG _ _ _ (gsupp_liftAuthPrim1 hw0 shcrCapG _ _ _ hrs0)))

private theorem gsupp_preCheckHC_ue_pk {w : ℕ} (hw0 : 0 < w)
    (S : Setup) (K : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : ℕ}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {d : pauseValTy}
    (hd0 : some d ∈ gsupp _ (ansG hw0 shcrCapG) (wireEval (trL hw0 (preCheckHC S K opk st x)) ρ)) :
    d.2.2.2.1.2.1.length ≤ L_ecPk := by
  let xv := (mapExpr (v x)).eval ρ
  have hB := gsupp_preCheckHC_some hw0 shcrCapG S K opk st x ρ hst
    (L_qIk := xv.2.2.1.1.length)
    (L_qSpk := xv.2.2.1.2.2.1.length)
    (L_qSig := max xv.2.2.1.2.2.2.1.length xv.2.2.1.2.2.2.2.2.2.2.length)
    (L_qOpk := Option.elim xv.2.2.1.2.2.2.2.1 0 (fun o => o.2.length))
    (L_qPqspk := xv.2.2.1.2.2.2.2.2.2.1.length)
    (L_pt := max xv.2.2.2.1.length xv.2.2.2.2.length)
    le_rfl le_rfl (Nat.le_max_left _ _)
    (fun o ho => by change xv.2.2.1.2.2.2.2.1 = some o at ho; rw [ho]; exact le_rfl)
    le_rfl (Nat.le_max_right _ _) (Nat.le_max_left _ _) (Nat.le_max_right _ _) hd0
  exact hB.ue_pk

attribute [local irreducible] preCheckHC checkSigsHC hkdfOrRoC rootRoC

private theorem shcrRespOK_of_finishSendSpec {uPk sc2 : Bytes} (huPk : uPk.length ≤ 29127)
    (hsc2 : sc2.length ≤ 29127) {r : authRT.denote}
    (h : ShcrFinishSendRespSpec shcrCapG uPk sc2 r) : ShcrRespOK r := by
  have hXb : shcrCapG (.inl .x25519Base) / 9 ≤ 29127 := capG_xb_14563.trans (by decide)
  rcases h with rfl | ⟨wm, rfl, hik, hek, hsc, heph, hsp, hct⟩ |
      ⟨dr, rk, ck, wm, rfl, hd1, hd2, hd3, hrk, hck, hik, hek, hsc, heph, hsp, hct⟩
  · trivial
  · exact ⟨by change wm.1.1.length ≤ _; rw [hik]; exact huPk, hek.trans hXb,
      by change wm.1.2.2.2.2.2.length ≤ _; rw [hsc]; exact hsc2, heph.trans hXb,
      hsp.trans capG_spqrSend_932068, hct.trans capG_aeadEnc_932068⟩
  · exact ⟨hd1.trans (by decide), hd2.trans (by decide), hd3.trans (by decide),
      hrk.trans (by decide), hck.trans capG_next_29127,
      by change wm.1.1.length ≤ _; rw [hik]; exact huPk, hek.trans hXb,
      by change wm.1.2.2.2.2.2.length ≤ _; rw [hsc]; exact hsc2, heph.trans hXb,
      hsp.trans capG_spqrSend_932068, hct.trans capG_aeadEnc_932068⟩

private theorem gsupp_shcrFinishSendKC_resp {w : ℕ} (hw0 : 0 < w) (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : ℕ}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (huPk : ((mapExpr (v d)).eval ρ).2.2.2.1.2.1.length ≤ 29127)
    (hsc2 : ((mapExpr (v sc)).eval ρ).2.length ≤ 29127)
    {out : (embedTy FinTy).denote}
    (hout0 : InGsuppL hw0 shcrCapG (shcrFinishSendKC K_on K_ro st d ks sc) ρ out) :
    ShcrRespOK out.1 :=
  shcrRespOK_of_finishSendSpec huPk hsc2
    (gsupp_shcrFinishSendKC_resp_spec hw0 shcrCapG K_on K_ro st d ks sc ρ hst hout0)

private theorem gsupp_shcrFinC_resp_eq {w : ℕ} (hw0 : 0 < w)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (sid : Expr lOps Δ sessionIdTy)
    (pqspkPk : Expr lOps Δ (B 1568)) (sc : Var Γ₂ (.prod (B 32) (B 1568)))
    (out : Var Γ₃ FinTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (ρ : Env (embedCtx Δ)) {r : (embedTy SCS).denote}
    (hr : InGsuppL hw0 shcrCapG (shcrFinC s sid pqspkPk sc out) ρ r) :
    r.1 = ((mapExpr (v out)).eval ρ).1 := by
  have hr0 := hr.mem
  unfold shcrFinC letV caseOptV at hr0
  dsimp only [Comp.letC] at hr0
  have hr1 := mem_gsupp_trL_letV hw0 shcrCapG (.pair sid pqspkPk) _ ρ hr0
  rcases mem_gsupp_trL_caseOpt hw0 shcrCapG _ _ _ _ hr1 with ⟨_, hnone⟩ | ⟨b', _, hsome⟩
  · have hret := congrArg Prod.fst (mem_gsupp_trL_ret hw0 shcrCapG _ _ hnone)
    simpa only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_step] using hret
  · have hret := congrArg Prod.fst (mem_gsupp_trL_ret hw0 shcrCapG _ _ hsome)
    simpa only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_step] using hret

private theorem gsupp_syncShcrShadowRespC_resp_eq {w : ℕ} (hw0 : 0 < w)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (scsE : Expr pqAtomicOps Γ (.prod authRespAtomicTy (embedTy shcrStTy)))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    {out : (Ty.prod authRespAtomicTy (.prod (embedTy shcrStTy) roBothAvlTy)).denote}
    (hout : InGsuppShcr hw0 shcrCapG (syncShcrShadowRespC cap scsE roBothE) ρ out) :
    out.1 = (scsE.eval ρ).1 := by
  unfold syncShcrShadowRespC at hout
  obtain ⟨p0, hp0, h1⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hout
  have hp0Eq := inGsuppShcr_ret hw0 shcrCapG _ _ hp0
  obtain ⟨_, _, h2⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ h1
  have h2Eq := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ h2)
  dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1] at hp0Eq h2Eq
  exact h2Eq.trans (congrArg (fun p => p.1.1) hp0Eq)

private def shcrSendAfterSamplers (S : Setup) (K_on K_ro : ℕ)
    {Γ_s Γ_st Γ_d Γ_ekSk Γ_coins Γ_ephSk Γ_spqr Δ : List (Ty lSig)}
    (s : Var Γ_s shcrStTy) (st : Var Γ_st authStateTy) (d : Var Γ_d pauseTy)
    (ekSk : Var Γ_ekSk (B 32)) (coins : Var Γ_coins (B 32))
    (ephSk : Var Γ_ephSk (B 32)) (spqrCoins : Var Γ_spqr (B 32))
    [Ext Γ_s Δ] [Ext Γ_st Δ] [Ext Γ_d Δ] [Ext Γ_ekSk Δ]
    [Ext Γ_coins Δ] [Ext Γ_ephSk Δ] [Ext Γ_spqr Δ] :
    Comp lOps lIface Δ SCS :=
  letV (pdBu (v d)) fun bu =>
  bindV (checkSigsHC S K_on st bu) fun ok =>
  .iteC (.boolNot (v ok)) (.ret (.pair aNone (v s))) <|
  bindV (.queryPrim .kemEncaps (.pair (buPqspkB (v bu)) (v coins))) fun enc =>
  caseOptV (v enc)
    (.ret (.pair aNone (scUpd (v s) (cnt := .add (scCnt (v s)) (.litNat 1))))) fun sc =>
  letV (.pair (v ekSk) (.pair (v ephSk) (v spqrCoins))) fun ks =>
  bindV (shcrFinishSendKC K_on K_ro st d ks sc) fun out =>
  shcrFinC s (pdSid (v d)) (buPqspkB (v bu)) sc out

private theorem shcrSendKC_eq (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    shcrSendKC S K_on K_ro opk s x =
      (.iteC (sendGuardE opk (v x)) (.ret (.pair aNone (v s))) <|
      letV (scBase (v s)) fun st =>
      bindV (preCheckHC S K_on opk st x) fun pc =>
      caseOptV (v pc) (.ret (.pair aNone (v s))) fun d =>
      bindV .sampleBytes32 fun ekSk =>
      bindV .sampleBytes32 fun coins =>
      bindV .sampleBytes32 fun ephSk =>
      bindV .sampleBytes32 fun spqrCoins =>
      shcrSendAfterSamplers S K_on K_ro s st d ekSk coins ephSk spqrCoins :
        Comp lOps lIface Δ SCS) := by
  delta shcrSendKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHsH.shcrSendKC
    shcrSendAfterSamplers
  rfl

private theorem gsupp_shcrSendAfterSamplers_resp {w : ℕ} (hw0 : 0 < w)
    (S : Setup) (K_on K_ro : ℕ)
    {Γ_s Γ_st Γ_d Γ_ekSk Γ_coins Γ_ephSk Γ_spqr Δ : List (Ty lSig)}
    (s : Var Γ_s shcrStTy) (st : Var Γ_st authStateTy) (d : Var Γ_d pauseTy)
    (ekSk : Var Γ_ekSk (B 32)) (coins : Var Γ_coins (B 32))
    (ephSk : Var Γ_ephSk (B 32)) (spqrCoins : Var Γ_spqr (B 32))
    [Ext Γ_s Δ] [Ext Γ_st Δ] [Ext Γ_d Δ] [Ext Γ_ekSk Δ]
    [Ext Γ_coins Δ] [Ext Γ_ephSk Δ] [Ext Γ_spqr Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : ℕ}
    (hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hdPk : ((mapExpr (v d)).eval ρ).2.2.2.1.2.1.length ≤ 29127)
    {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 shcrCapG
      (shcrSendAfterSamplers S K_on K_ro s st d ekSk coins ephSk spqrCoins) ρ out) :
    ShcrRespOK out.1 := by
  revert hout; delta shcrSendAfterSamplers; intro hout
  obtain ⟨buV, _, hout⟩ := step_letV hw0 hout
  obtain ⟨ok, _, hout⟩ := step_bindV hw0 hout
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ _ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq : out.1 = (mapExpr (aNone (Γ := _))).eval _ :=
      congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    rw [heq]; exact respOK_aNone _
  obtain ⟨enc, henc, hout⟩ := step_bindV hw0 hout
  rcases step_caseOptV hw0 hout with ⟨_, hnone⟩ | ⟨sc, hscEq, hout⟩
  · have heq : out.1 = (mapExpr (aNone (Γ := _))).eval _ :=
      congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    rw [heq]; exact respOK_aNone _
  simp only [eval_mapExpr_v_vz] at hscEq
  have henc0 := (transport_prop (InGsuppL hw0 shcrCapG _ _) hscEq.symm henc).mem
  have hsc2 : sc.2.length ≤ 29127 :=
    (gsupp_q_kemEncaps_len hw0 shcrCapG _ _ henc0).2.trans capG_encaps_29127
  obtain ⟨ksV, _, hout⟩ := step_letV hw0 hout
  obtain ⟨finOut, hfinOut, hout⟩ := step_bindV hw0 hout
  have hfinEq := gsupp_shcrFinC_resp_eq hw0 _ _ _ _ _ _ hout
  simp only [eval_mapExpr_v_vz] at hfinEq
  rw [hfinEq]
  refine gsupp_shcrFinishSendKC_resp hw0 K_on K_ro _ _ _ _ _
    (L_ecPk := L_ecPk) (L_kemPk := L_kemPk) (L_kemSk := L_kemSk)
    (L_roKey := L_roKey) (L_rtKey := L_rtKey) ?_ ?_ ?_ hfinOut
  · simpa only [eval_mapExpr_v_step] using hstVB
  · simpa only [eval_mapExpr_v_step] using hdPk
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hsc2

private theorem gsupp_shcrSendKC_resp {w : ℕ} (hw0 : 0 < w)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hEc : L_ecPk ≤ 29127) {out : (embedTy SCS).denote}
    (hout0 : InGsuppL hw0 shcrCapG (shcrSendKC S K_on K_ro opk s x) ρ out) :
    ShcrRespOK out.1 := by
  have hout := inGsuppL_congr hw0 (shcrSendKC_eq S K_on K_ro opk s x) hout0
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ ρ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq : out.1 = (mapExpr (aNone (Γ := Δ))).eval ρ :=
      congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    rw [heq]; exact respOK_aNone ρ
  obtain ⟨stV, hstV, hout⟩ := step_letV hw0 hout
  simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey stV :=
    transport_prop (ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey) hstV hs.base_ok
  obtain ⟨pc, hpc, hout⟩ := step_bindV hw0 hout
  rcases step_caseOptV hw0 hout with ⟨_, hnone⟩ | ⟨d, hdEq, hout⟩
  · have heq : out.1 = (mapExpr (aNone (Γ := _))).eval _ :=
      congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    rw [heq]; exact respOK_aNone _
  simp only [eval_mapExpr_v_vz] at hdEq
  have hpc0 := (transport_prop (InGsuppL hw0 shcrCapG _ _) hdEq.symm hpc).mem
  have hdPk : d.2.2.2.1.2.1.length ≤ 29127 :=
    (gsupp_preCheckHC_ue_pk hw0 S K_on opk .vz x _
      (L_ecPk := L_ecPk) (L_kemPk := L_kemPk) (L_kemSk := L_kemSk)
      (L_roKey := L_roKey) (L_rtKey := L_rtKey)
      (by simpa only [eval_mapExpr_v_vz] using hstVB) hpc0).trans hEc
  obtain ⟨ekSk, _, hout⟩ := step_bindV hw0 hout
  obtain ⟨coins, _, hout⟩ := step_bindV hw0 hout
  obtain ⟨ephSk, _, hout⟩ := step_bindV hw0 hout
  obtain ⟨spqrCoins, _, hout⟩ := step_bindV hw0 hout
  refine gsupp_shcrSendAfterSamplers_resp hw0 S K_on K_ro s .vz .vz .vz .vz .vz .vz _
    (L_ecPk := L_ecPk) (L_kemPk := L_kemPk) (L_kemSk := L_kemSk)
    (L_roKey := L_roKey) (L_rtKey := L_rtKey) ?_ ?_ hout
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hstVB
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hdPk

private theorem gsupp_shcrResumeKC_resp {w : ℕ} (hw0 : 0 < w)
    (K_on1 K_ro : ℕ) {Γ₁ Γ₂ Γ₃ Δ : List (Ty lSig)}
    (sc : Var Γ₁ (.prod (B 32) (B 1568))) (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (hdPk : ((mapExpr (v d)).eval ρ).2.2.2.1.2.1.length ≤ 29127)
    (hsc2 : ((mapExpr (v sc)).eval ρ).2.length ≤ 29127)
    {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 shcrCapG (shcrResumeKC K_on1 K_ro sc d s) ρ out) :
    ShcrRespOK out.1 := by
  revert hout
  delta shcrResumeKC
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrResumeKC
  intro hout
  obtain ⟨stV, hstV, hout⟩ := step_letV hw0 hout
  simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey stV :=
    transport_prop (ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey) hstV hs.base_ok
  obtain ⟨ekSk, _, hout⟩ := step_bindV hw0 hout
  obtain ⟨ephSk, _, hout⟩ := step_bindV hw0 hout
  obtain ⟨spqrCoins, _, hout⟩ := step_bindV hw0 hout
  obtain ⟨ksV, _, hout⟩ := step_letV hw0 hout
  obtain ⟨finOut, hfinOut, hout⟩ := step_bindV hw0 hout
  obtain ⟨r, hr, hout⟩ := step_bindV hw0 hout
  have hrEq := gsupp_shcrFinC_resp_eq hw0 _ _ _ _ _ _ hr
  simp only [eval_mapExpr_v_vz] at hrEq
  have houtEq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
  simp only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_vz] at houtEq
  rw [houtEq, hrEq]
  refine gsupp_shcrFinishSendKC_resp hw0 K_on1 K_ro _ _ _ _ _
    (L_ecPk := L_ecPk) (L_kemPk := L_kemPk) (L_kemSk := L_kemSk)
    (L_roKey := L_roKey) (L_rtKey := L_rtKey) ?_ ?_ ?_ hfinOut
  · simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using hstVB
  · simpa only [eval_mapExpr_v_step] using hdPk
  · simpa only [eval_mapExpr_v_step] using hsc2

private theorem shcrRespOK_of_recvSpec {r : authRT.denote}
    (h : ShcrRecvRespSpec shcrCapG r) : ShcrRespOK r := by
  rcases h with rfl | rfl | ⟨dr, rk, ck, pt, rfl, hd1, hd2, hd3, hrk, hck, hpt⟩
  · trivial
  · trivial
  · exact ⟨hd1.trans (by decide), hd2.trans (by decide), hd3.trans (by decide),
      hrk.trans (by decide), hck.trans capG_next_29127, hpt.trans capG_aeadDec_932068⟩

private theorem gsupp_recvTailKC_resp {w : ℕ} (hw0 : 0 < w)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy)
    (kE : Var Γ₃ principalEntryTy) (bE : Var Γ₄ spkBundleEntryTy)
    (oSk? : Expr lOps Δ (.opt (B 32)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : ℕ}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote}
    (hout0 : InGsuppL hw0 shcrCapG (recvTailKC S K_on K_ro opk st x kE bE oSk?) ρ out) :
    ShcrRespOK out.1 :=
  shcrRespOK_of_recvSpec
    (gsupp_recvTailKC_resp_spec hw0 shcrCapG S K_on K_ro opk st x kE bE oSk? ρ hst hout0)

private theorem gsupp_recvKB_resp {w : ℕ} (hw0 : 0 < w)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : ℕ}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy RS).denote}
    (hout : InGsuppL hw0 shcrCapG (recvKB S K_on K_ro opk st x) ρ out) :
    ShcrRespOK out.1 := by
  revert hout
  delta recvKB Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.recvKB
  unfold letV caseOptV bindV
  dsimp only [Comp.letC, Comp.iteC]
  intro hout
  obtain ⟨msgV, _, hout⟩ := inGsuppL_letV' hw0 shcrCapG _ _ ρ hout
  obtain ⟨hdrV, _, hout⟩ := inGsuppL_letV' hw0 shcrCapG _ _ _ hout
  obtain ⟨kjoV, _, hout⟩ := inGsuppL_letV' hw0 shcrCapG _ _ _ hout
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ _ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ _ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
  obtain ⟨ok, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  rcases inGsuppL_ite hw0 shcrCapG _ _ _ _ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
    simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ _ hout with ⟨_, hnone⟩ | ⟨kE, _, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ _ hout with ⟨_, hnone⟩ | ⟨bE, _, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
  obtain ⟨kE', _, hout⟩ := inGsuppL_letV' hw0 shcrCapG _ _ _ hout
  obtain ⟨bE', _, hout⟩ := inGsuppL_letV' hw0 shcrCapG _ _ _ hout
  cases opk
  · simp only [Bool.false_eq_true, ↓reduceIte] at hout
    exact gsupp_recvTailKC_resp hw0 S K_on K_ro false st x _ _ _ _
      (by simpa only [eval_mapExpr_v_step] using hst) hout
  · simp only [↓reduceIte] at hout
    rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ _ hout with ⟨_, hnone⟩ | ⟨oE, _, hout⟩
    · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
      simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
    rcases inGsuppL_ite hw0 shcrCapG _ _ _ _ hout with ⟨_, htrue⟩ | ⟨_, hout⟩
    · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ htrue)
      simp only [rs, eval_mapExpr_pair] at heq; rw [heq]; exact respOK_aNone _
    exact gsupp_recvTailKC_resp hw0 S K_on K_ro true st x _ _ _ _
      (by simpa only [eval_mapExpr_v_step] using hst) hout

private theorem gsupp_shcrAcceptKB_resp {w : ℕ} (hw0 : 0 < w)
    (S : Setup) (K_on K_ro : ℕ) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    {out : (embedTy SCS).denote}
    (hout : InGsuppL hw0 shcrCapG (shcrAcceptKB S K_on K_ro opk s x) ρ out) :
    ShcrRespOK out.1 := by
  revert hout
  delta shcrAcceptKB
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs.shcrAcceptKB
  unfold letV caseOptV bindV
  dsimp only [Comp.letC]
  intro hout
  obtain ⟨r, hr, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ ρ hout
  have hrOk : ShcrRespOK r.1 :=
    gsupp_onBase_resp hw0 s (fun g => recvKB S K_on K_ro opk g x) ρ
      (fun rsOut hrs => gsupp_recvKB_resp hw0 S K_on K_ro opk _ _ _
        (by simpa only [eval_mapExpr_v_vz] using hs.base_ok) hrs) hr
  obtain ⟨hdrV, _, hout⟩ := inGsuppL_letV' hw0 shcrCapG _ _ _ hout
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ _ hout with ⟨_, hnone⟩ | ⟨bE, _, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    simp only [eval_mapExpr_v_step] at heq; rw [heq]; exact hrOk
  obtain ⟨ss?, _, hout⟩ := inGsuppL_bind hw0 shcrCapG _ _ _ hout
  rcases inGsuppL_caseOpt hw0 shcrCapG _ _ _ _ hout with ⟨_, hnone⟩ | ⟨ss, _, hout⟩
  · have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hnone)
    simp only [eval_mapExpr_v_step] at heq; rw [heq]; exact hrOk
  have heq := congrArg Prod.fst (inGsuppL_ret hw0 shcrCapG _ _ hout)
  simp only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_v_step] at heq
  rw [heq]; exact hrOk

private theorem gsupp_roBaseShadowArmC_resp {w : ℕ} (hw0 : 0 < w)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (ρ : Env Γ) {L_key m hBnd : ℕ} (hAvl : RoAvlInv L_key m hBnd (sE.eval ρ).2.1)
    {out : (Ty.prod authRespAtomicTy authBaseShadowStTy).denote}
    (hout : InGsuppShcr hw0 shcrCapG (roBaseShadowArmC aiAuthPrim cap sE secE) ρ out) :
    ShcrRespKind1OK out.1 := by
  unfold roBaseShadowArmC roShadowStepC at hout
  obtain ⟨p0, hp0, h1⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hout
  have hp0Eq := inGsuppShcr_ret hw0 shcrCapG _ _ hp0
  obtain ⟨stepOut, hstep, hret⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ h1
  have hretEq := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hret)
  have hdk32 : DrKeyBytes32 stepOut.1 := by
    obtain ⟨q0, hq0, hs1⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hstep
    have hq0Eq := inGsuppShcr_ret hw0 shcrCapG _ _ hq0
    obtain ⟨sr, hsr, hs2⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hs1
    have hTbl : (Expr.fst (.snd (.v0 : Expr pqAtomicOps _ _))).eval
        (.cons q0 (.cons p0 ρ)) = (sE.eval ρ).2.1 := by
      change q0.2.1 = (sE.eval ρ).2.1
      rw [hq0Eq, hp0Eq]
      rfl
    have hHitInv := (avlSearchB192C_gsupp_inv
      (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 shcrCapG) cap
      (V := _root_.ReductionDsl.drKeyT (ℓ := 0) (Pt := Empty))
      (PK := fun (bs : List (BitVec 8)) => bs.length ≤ L_key) (PV := DrKeyBytes32)
      hsr.mem hTbl hAvl).1
    rcases inGsuppShcr_caseOpt hw0 shcrCapG _ _ _ _ hs2 with ⟨_, hmiss⟩ | ⟨v0, hv0Eq, hhit⟩
    · obtain ⟨dk, hdk, hs3⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hmiss
      have hdkL := gsupp_sampleDrKey96_len hw0 shcrCapG _ hdk.mem
      obtain ⟨_, _, hs4⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hs3
      have hfin := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hs4)
      dsimp only [Expr.eval, Env.get, Expr.v1] at hfin
      rw [hfin]
      exact ⟨hdkL.1.le, hdkL.2.1.le, hdkL.2.2.le⟩
    · have hfin := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hhit)
      dsimp only [Expr.eval, Env.get, Expr.v0] at hv0Eq hfin
      rw [hfin]
      exact hHitInv v0 hv0Eq
  rw [hretEq]
  exact respOK_aDrKeyAtomic (.fst .v0) (.cons stepOut (.cons p0 ρ)) hdk32

private theorem gsupp_roRootBaseShadowArmC_resp {w : ℕ} (hw0 : 0 < w)
    (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ authBaseShadowStTy) (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32)))
    (ρ : Env Γ) {L_key m hBnd : ℕ} (hAvl : RoRootAvlInv L_key m hBnd (sE.eval ρ).2.2)
    {out : (Ty.prod authRespAtomicTy authBaseShadowStTy).denote}
    (hout : InGsuppShcr hw0 shcrCapG (roRootBaseShadowArmC aiAuthPrim cap sE inpE) ρ out) :
    ShcrRespKind1OK out.1 := by
  unfold roRootBaseShadowArmC roRootShadowStepC at hout
  obtain ⟨p0, hp0, h1⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hout
  have hp0Eq := inGsuppShcr_ret hw0 shcrCapG _ _ hp0
  obtain ⟨stepOut, hstep, hret⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ h1
  have hretEq := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hret)
  have hkp32 : Pair32Bytes32 stepOut.1 := by
    obtain ⟨q0, hq0, hs1⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hstep
    have hq0Eq := inGsuppShcr_ret hw0 shcrCapG _ _ hq0
    obtain ⟨sr, hsr, hs2⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hs1
    have hTbl : (Expr.fst (.snd (.v0 : Expr pqAtomicOps _ _))).eval
        (.cons q0 (.cons p0 ρ)) = (sE.eval ρ).2.2 := by
      change q0.2.1 = (sE.eval ρ).2.2
      rw [hq0Eq, hp0Eq]
      rfl
    have hHitInv := (avlSearchPair32C_gsupp_inv
      (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 shcrCapG) cap
      (V := .prod (PB 32) (PB 32))
      (PK := fun (p : List (BitVec 8) × List (BitVec 8)) =>
        p.1.length ≤ L_key ∧ p.2.length ≤ L_key) (PV := Pair32Bytes32)
      hsr.mem hTbl hAvl).1
    rcases inGsuppShcr_caseOpt hw0 shcrCapG _ _ _ _ hs2 with ⟨_, hmiss⟩ | ⟨v0, hv0Eq, hhit⟩
    · obtain ⟨rkck, hrkck, hs3⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hmiss
      have hrkckL : Pair32Bytes32 rkck := by
        obtain ⟨rk, hrk, hc1⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hrkck
        obtain ⟨ck, hck, hc2⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hc1
        have hc2Eq := inGsuppShcr_ret hw0 shcrCapG _ _ hc2
        dsimp only [Expr.eval, Env.get, Expr.v0, Expr.v1] at hc2Eq
        rw [hc2Eq]
        exact ⟨(gsupp_sampleBytes32_len hw0 shcrCapG _ hrk.mem).le,
          (gsupp_sampleBytes32_len hw0 shcrCapG _ hck.mem).le⟩
      obtain ⟨_, _, hs4⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ hs3
      have hfin := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hs4)
      dsimp only [Expr.eval, Env.get, Expr.v1] at hfin
      rw [hfin]; exact hrkckL
    · have hfin := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hhit)
      dsimp only [Expr.eval, Env.get, Expr.v0] at hv0Eq hfin
      rw [hfin]; exact hHitInv v0 hv0Eq
  rw [hretEq]
  exact respOK_aRootKdfAtomic (.fst .v0) (.cons stepOut (.cons p0 ρ)) hkp32

/-! ## 3. Phase-Level Response Bounds & Public Serializer Closers -/

private theorem kind0_not_ro {S : Setup} (q : AuthQuery S) (hk : authQueryKind q = 0)
    (sec : Bytes)
    (hv : ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec))))))))) : False := by
  cases q <;>
    first
    | (simp [authQueryKind] at hk; done)
    | (dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hv; nomatch hv)

private theorem kind0_not_roRoot {S : Setup} (q : AuthQuery S) (hk : authQueryKind q = 0)
    (inp : Bytes × Bytes)
    (hv : ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inp)))))))))) : False := by
  cases q <;>
    first
    | (simp [authQueryKind] at hk; done)
    | (dsimp only [authCodec, _root_.SignalPqxdh.Costed.authQenc] at hv; nomatch hv)

private theorem kind1_qenc_cases {S : Setup} (q : AuthQuery S) (hk : authQueryKind q = 1) :
    (∃ sec, ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec))))))))) ∨
    (∃ inp, ((authCodec S).qenc q : authQueryAtomicTy.denote) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl inp)))))))))) := by
  cases q with
  | roQuery sec => exact .inl ⟨sec, rfl⟩
  | roRootQuery rk dh => exact .inr ⟨(rk, dh), rfl⟩
  | _ => simp [authQueryKind] at hk

private theorem authQueryKind_zero_or_one {S : Setup} (t : AuthQuery S) :
    authQueryKind t = 0 ∨ authQueryKind t = 1 := by
  cases t <;> simp [authQueryKind]

private theorem gsupp_shcrInlWrap_resp {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {S : Setup} {c : Comp pqAtomicOps pqAuthPrimIface Γ
      (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))}
    {ρ : Env Γ} {r : (authCodec S).R.denote} {s' : shcrValTy × roBothAvlTy.denote}
    (hc : ∀ z, InGsuppShcr hw0 shcrCapG c ρ z → ShcrRespOK z.1)
    (h : InGsuppShcr hw0 shcrCapG (.bind c (.ret (.inl .v0))) ρ
      (.inl (r, s') : (Ty.sum (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
        (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))).denote)) :
    ShcrRespOK r := by
  obtain ⟨z, hz, hinl⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ h
  have hzr : r = z.1 := congrArg Prod.fst (Sum.inl.inj (inGsuppShcr_ret hw0 shcrCapG _ _ hinl))
  rw [hzr]; exact hc z hz

private theorem gsupp_arm_genSpk_resp {S : Setup} {w : ℕ} (hw0 : 0 < w) (Fk : AuthKindFuels)
    {s : shcrValTy × roBothAvlTy.denote} {qv : ((authCodec S).Q).denote} {v2 : ℕ × ℕ}
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hEc : L_ecPk ≤ 29127) (hKemPk : L_kemPk ≤ 29127)
    {z : (authCodec S).R.denote × (shcrValTy × roBothAvlTy.denote)}
    (ho : InGsuppShcr hw0 shcrCapG
      (.bind (liftAuthPrim1
          (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
            shcrGenSpkB S Fk.K_on s0 x0) (.pair (.fst .v1) .v0))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2)))))
      (.cons (t := .prod .nat .nat) v2 (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
        (.cons (t := (authCodec S).Q) qv .nil))) z) : ShcrRespOK z.1 := by
  obtain ⟨scs, hscs, hret⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ ho
  rw [congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hret)]
  exact gsupp_shcrGenSpkB_resp hw0 S Fk.K_on _ _ _ (by shcr_eval_exact hs) hEc hKemPk
    (inGsuppL_letV hw0 shcrCapG _ _ _ (inGsuppL_letV hw0 shcrCapG _ _ _ (gsupp_liftAuthPrim1 hw0 shcrCapG _ _ _ hscs)))

private theorem gsupp_arm_send_resp {S : Setup} {w : ℕ} (hw0 : 0 < w) (Fk : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (pairE : Expr pqAtomicOps Γ (.prod (embedTy shcrStTy) authSendQAtomicTy))
    (roE : Expr pqAtomicOps (embedTy SCS :: Γ) roBothAvlTy) (ρ : Env Γ)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt (pairE.eval ρ).1)
    (hEc : L_ecPk ≤ 29127)
    {z : (authCodec S).R.denote × (shcrValTy × roBothAvlTy.denote)}
    (ho : InGsuppShcr hw0 shcrCapG
      (.bind (liftAuthPrim1
          (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
            shcrSendKC S Fk.K_on Fk.K_ro opk s0 x0) pairE)
        (syncShcrShadowRespC Fk.K_cap .v0 roE)) ρ z) : ShcrRespOK z.1 := by
  obtain ⟨scs, hscs, hsync⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ ho
  rw [gsupp_syncShcrShadowRespC_resp_eq hw0 Fk.K_cap .v0 roE _ hsync]
  exact gsupp_shcrSendKC_resp hw0 S Fk.K_on Fk.K_ro opk _ _ _ (by shcr_eval_exact hs) hEc
    (inGsuppL_letV hw0 shcrCapG _ _ _ (inGsuppL_letV hw0 shcrCapG _ _ _ (gsupp_liftAuthPrim1 hw0 shcrCapG _ _ _ hscs)))

private theorem gsupp_arm_recv_resp {S : Setup} {w : ℕ} (hw0 : 0 < w) (Fk : AuthKindFuels) (opk : Bool)
    {s : shcrValTy × roBothAvlTy.denote} {qv : ((authCodec S).Q).denote} {vRecv : authRecvQAtomicTy.denote}
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    {z : (authCodec S).R.denote × (shcrValTy × roBothAvlTy.denote)}
    (ho : InGsuppShcr hw0 shcrCapG
      (.bind (liftAuthPrim1
          (letV (.fst (.var .zero)) fun s0 => letV (.snd (.var (.succ .zero))) fun x0 =>
            shcrAcceptKB S Fk.K_on Fk.K_ro opk s0 x0) (.pair (.fst .v1) .v0))
        (syncShcrShadowRespC Fk.K_cap .v0 (.snd .v2)))
      (.cons vRecv (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
        (.cons (t := (authCodec S).Q) qv .nil))) z) : ShcrRespOK z.1 := by
  obtain ⟨scs, hscs, hsync⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ ho
  rw [gsupp_syncShcrShadowRespC_resp_eq hw0 Fk.K_cap .v0 (.snd .v2) _ hsync]
  exact gsupp_shcrAcceptKB_resp hw0 S Fk.K_on Fk.K_ro opk _ _ _ (by shcr_eval_exact hs)
    (inGsuppL_letV hw0 shcrCapG _ _ _ (inGsuppL_letV hw0 shcrCapG _ _ _ (gsupp_liftAuthPrim1 hw0 shcrCapG _ _ _ hscs)))

private theorem gsupp_handlePost_kind0_resp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrValTy × roBothAvlTy.denote} {t : AuthQuery S} (hk : authQueryKind t = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hEc : L_ecPk ≤ 29127) (hKemPk : L_kemPk ≤ 29127)
    {v : (authCodec S).R.denote × (shcrValTy × roBothAvlTy.denote)}
    (hv0 : v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (trShcr hw0 (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)))
        (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
          (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)))) :
    ShcrRespOK v.1 := by
  let Fk := AuthKindFuels.ofBudget S b
  let qv : ((authCodec S).Q).denote := (authCodec S).qenc t
  have hqv : qv = (authCodec S).qenc t := rfl
  have hv : InGsuppShcr hw0 shcrCapG (shcrKindHandlePostC S Fk)
      (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s (.cons (t := (authCodec S).Q) qv .nil)) v := ⟨hv0⟩
  unfold shcrKindHandlePostC at hv
  exact gsupp_dispatchAuthQ hw0 shcrCapG
    (Γ := [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q])
    (out := .prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
    (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _
    (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s (.cons (t := (authCodec S).Q) qv .nil))
    (P := fun o => ShcrRespOK o.1) hv
    (fun _ _ ho => gsupp_shcrBaseArmC_resp hw0 S (fun st u => initPrin1KeyKB Fk st u) _ s _
      (fun _ hrs => gsupp_initPrin1KeyFuelB_resp hw0 Fk.K_on _ _ _ hrs) ho)
    (fun _ _ ho => gsupp_shcrBaseArmC_resp hw0 S (fun st u => corruptKB Fk st u) _ s _
      (fun _ hrs => gsupp_corruptB_resp hw0 Fk.K_on _ _ _ (by shcr_eval_exact hs.base_ok) hrs) ho)
    (fun _ _ ho => gsupp_arm_genSpk_resp hw0 Fk hs hEc hKemPk ho)
    (fun _ _ ho => gsupp_shcrBaseArmC_resp hw0 S (fun st x => genOpkKB Fk st x) _ s _
      (fun _ hrs => gsupp_genOpkB_resp hw0 Fk.K_on _ _ _ hrs) ho)
    (fun _ _ ho => gsupp_arm_send_resp hw0 Fk true (.pair (.fst .v1) .v0) (.snd .v2) _ hs hEc ho)
    (fun _ _ ho => gsupp_arm_send_resp hw0 Fk false (.pair (.fst .v1) .v0) (.snd .v2) _ hs hEc ho)
    (fun _ _ ho => gsupp_arm_recv_resp hw0 Fk true hs ho)
    (fun _ _ ho => gsupp_arm_recv_resp hw0 Fk false hs ho)
    (fun v8 hv8 _ => False.elim (kind0_not_ro t hk v8 (hqv ▸ hv8)))
    (fun v9 hv9 _ => False.elim (kind0_not_roRoot t hk v9 (hqv ▸ hv9)))
    (fun _ _ ho => by rw [congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ ho)]; exact respOK_aNoneAtomic _)
    (fun _ _ ho => gsupp_shcrBaseArmC_resp hw0 S (fun st sk => registerKB st sk) _ s _
      (fun _ hrs => gsupp_registerB_resp hw0 _ _ _ hrs) ho)

private theorem gsupp_handlePost_kind1_resp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrValTy × roBothAvlTy.denote} {t : AuthQuery S} (hk : authQueryKind t = 1)
    {L_key m hBnd : ℕ} (hAvl : RoBothAvlInv L_key m hBnd s.2)
    {v : (authCodec S).R.denote × (shcrValTy × roBothAvlTy.denote)}
    (hv0 : v ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) (ansG hw0 shcrCapG)
      (wireEval (trShcr hw0 (shcrKindHandlePostC S (AuthKindFuels.ofBudget S b)))
        (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
          (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)))) :
    ShcrRespKind1OK v.1 := by
  let Fk := AuthKindFuels.ofBudget S b
  let qv : ((authCodec S).Q).denote := (authCodec S).qenc t
  have hqv : qv = (authCodec S).qenc t := rfl
  have hOff := kind1_qenc_cases t hk
  have hv : InGsuppShcr hw0 shcrCapG (shcrKindHandlePostC S Fk)
      (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
        (.cons (t := (authCodec S).Q) qv .nil)) v := ⟨hv0⟩
  unfold shcrKindHandlePostC at hv
  exact gsupp_dispatchAuthQ hw0 shcrCapG
    (Γ := [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q])
    (out := .prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
    (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _
    (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
      (.cons (t := (authCodec S).Q) qv .nil))
    (P := fun o => ShcrRespKind1OK o.1) hv
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ _ ho => by
      obtain ⟨roOut, hro, hret⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ ho
      have heq : v.1 = roOut.1 := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hret)
      rw [heq]; exact gsupp_roBaseShadowArmC_resp hw0 Fk.K_cap _ _ _ hAvl.1 hro)
    (fun _ _ ho => by
      obtain ⟨rtOut, hrt, hret⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ ho
      have heq : v.1 = rtOut.1 := congrArg Prod.fst (inGsuppShcr_ret hw0 shcrCapG _ _ hret)
      rw [heq]; exact gsupp_roRootBaseShadowArmC_resp hw0 Fk.K_cap _ _ _ hAvl.2 hrt)
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))
    (fun _ he _ => by change qv = _ at he; rcases hOff with ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hqv, h] at he; nomatch he))

private theorem gsupp_handlePre_kind0_resp {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s s' : shcrValTy × roBothAvlTy.denote} {t : AuthQuery S} (hk : authQueryKind t = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hEc : L_ecPk ≤ 29127) (hKemPk : L_kemPk ≤ 29127)
    {r : (authCodec S).R.denote}
    (hv0 : (.inl (r, s') :
      (Ty.sum (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
        (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))).denote) ∈
      gsupp (kiPrJ w hw0) (auShcrAns w hw0)
        (wireEval (trShcr hw0 (shcrKindHandlePreC S (AuthKindFuels.ofBudget S b)))
          (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
            (.cons (t := (authCodec S).Q) ((authCodec S).qenc t) .nil)))) :
    ShcrRespOK r := by
  let Fk := AuthKindFuels.ofBudget S b
  let qv : ((authCodec S).Q).denote := (authCodec S).qenc t
  have hqv : qv = (authCodec S).qenc t := rfl
  let outTy : Ty pqAtomicSig :=
    .sum (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))
      (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))
  have hv : InGsuppShcr hw0 shcrCapG (shcrKindHandlePreC S Fk)
      (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s
        (.cons (t := (authCodec S).Q) qv .nil)) (.inl (r, s') : outTy.denote) := ⟨hv0⟩
  unfold shcrKindHandlePreC at hv
  exact gsupp_dispatchAuthQ hw0 shcrCapG
    (Γ := [.prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]) (out := outTy)
    (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _
    (.cons (t := .prod (embedTy shcrStTy) roBothAvlTy) s (.cons (t := (authCodec S).Q) qv .nil))
    (P := fun o => Sum.elim (fun p => ShcrRespOK p.1) (fun _ => True) o) hv
    (fun _ _ ho => gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_shcrBaseArmC_resp hw0 S
      (fun st u => initPrin1KeyKB Fk st u) _ s _ (fun _ hrs => gsupp_initPrin1KeyFuelB_resp hw0 Fk.K_on _ _ _ hrs) hz) ho)
    (fun _ _ ho => gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_shcrBaseArmC_resp hw0 S
      (fun st u => corruptKB Fk st u) _ s _ (fun _ hrs => gsupp_corruptB_resp hw0 Fk.K_on _ _ _ (by shcr_eval_exact hs.base_ok) hrs) hz) ho)
    (fun _ _ ho => gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_arm_genSpk_resp hw0 Fk hs hEc hKemPk hz) ho)
    (fun _ _ ho => gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_shcrBaseArmC_resp hw0 S
      (fun st x => genOpkKB Fk st x) _ s _ (fun _ hrs => gsupp_genOpkB_resp hw0 Fk.K_on _ _ _ hrs) hz) ho)
    (fun _ _ ho => by
      obtain ⟨_, _, hcase⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ ho
      rcases inGsuppShcr_caseOpt hw0 shcrCapG _ _ _ _ hcase with ⟨_, hnone⟩ | ⟨_, _, hret⟩
      · exact gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_arm_send_resp hw0 Fk true (.pair (.fst .v2) .v1) (.snd .v3) _ hs hEc hz) hnone
      · nomatch inGsuppShcr_ret hw0 shcrCapG _ _ hret)
    (fun _ _ ho => by
      obtain ⟨_, _, hcase⟩ := inGsuppShcr_bind hw0 shcrCapG _ _ _ ho
      rcases inGsuppShcr_caseOpt hw0 shcrCapG _ _ _ _ hcase with ⟨_, hnone⟩ | ⟨_, _, hret⟩
      · exact gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_arm_send_resp hw0 Fk false (.pair (.fst .v2) .v1) (.snd .v3) _ hs hEc hz) hnone
      · nomatch inGsuppShcr_ret hw0 shcrCapG _ _ hret)
    (fun _ _ ho => gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_arm_recv_resp hw0 Fk true hs hz) ho)
    (fun _ _ ho => gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_arm_recv_resp hw0 Fk false hs hz) ho)
    (fun v8 hv8 _ => False.elim (kind0_not_ro t hk v8 (hqv ▸ hv8)))
    (fun v9 hv9 _ => False.elim (kind0_not_roRoot t hk v9 (hqv ▸ hv9)))
    (fun _ _ ho => by
      dsimp only [Sum.elim]
      have hzr : r = (aNoneAtomicE.eval _) :=
        congrArg Prod.fst (Sum.inl.inj (inGsuppShcr_ret hw0 shcrCapG _ _ ho))
      rw [hzr]; exact respOK_aNoneAtomic _)
    (fun _ _ ho => gsupp_shcrInlWrap_resp hw0 (fun _ hz => gsupp_shcrBaseArmC_resp hw0 S
      (fun st sk => registerKB st sk) _ s _ (fun _ hrs => gsupp_registerB_resp hw0 _ _ _ hrs) hz) ho)

private theorem canonAuthPrimR2_resume_eq {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    (canonAuthPrimR2 W R).resume = canonAuthPrimC W R.resume := rfl

attribute [local irreducible] shcrKindInitC shcrKindHandlePreC shcrKindChDoneC
  shcrKindResumeC shcrKindHandlePostC shcrKindFinishC gsupp wireEval

/-- **Kind-0 (`authQueryKind t = 0`) `handlePre` response bit-length & serializer time bound.** -/
theorem auShcr_resp_tS_pre_kind0 (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    {s s' : (canonAuShcrR2 S b w hw0).σ.denote} {t : AuthQuery S} (hk : authQueryKind t = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hEc : L_ecPk ≤ 29127) (hKemPk : L_kemPk ≤ 29127)
    {r : (authCodec S).R.denote}
    (hv : .inl (r, s') ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    NoDhSecretsAuth r ∧
      (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 25000000 ∧
      30 + (authRSer w [true]).time r ≤ (canonAuthHeadlineFuels S b n).shcrTSP := by
  have hnd := canonAuShcr_noDhSecrets_handlePre S b hw0 (auShcrAns w hw0) s ((authCodec S).qenc t)
    r s' hv
  dsimp only [canonAuShcrR2, reSampR2, canonAuthPrimR2, mapQueryRed2, clampIn2,
    shcrAuth1KeyKindProgH] at s s' hv
  have hlen := shcrRespOK_encode_le t (gsupp_handlePre_kind0_resp (S := S) (b := b) hw0 hk hs hEc hKemPk hv)
  exact ⟨hnd, hlen, (shcr_authRSer_pre_tS_le (w := w) t (shcrTSP_ge_bound S b n) ⟨hnd, hlen⟩).2⟩

/-- **`handlePre` pause-challenge (`.inr (c, pv, s')`) byte-length & `pbSer` time bound.** -/
theorem auShcr_ch_tS_pre (S : Setup) (b : QueryBudget) {w n nQ : ℕ} (hw0 : 0 < w)
    {s s' : (canonAuShcrR2 S b w hw0).σ.denote} {pv : (canonAuShcrR2 S b w hw0).π.denote}
    {t : AuthQuery S} {c : Bytes}
    (ht : ((authGame S).encQ t).length ≤ nQ) (hnQ : nQ ≤ 2 ^ 20)
    (hc : .inr (c, pv, s') ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    c.length ≤ nQ / 9 ∧
      (BitCodec.encode c).length ≤ nQ ∧
      48 * (BitCodec.encode c).length + 76 ≤ (canonAuthHeadlineFuels S b n).shcrTSP ∧
      30 + (pbSer w 1568 [true]).time c ≤ (canonAuthHeadlineFuels S b n).shcrTSP := by
  have hbits : (BitCodec.encode c).length ≤ nQ :=
    (canonAuShcr_chPre_bits_le_encQ S b hw0 (auShcrAns w hw0) s t hc).trans ht
  have hbytes := bytes_encode_length c
  have h48 : 48 * (BitCodec.encode c).length + 76 ≤ (canonAuthHeadlineFuels S b n).shcrTSP := by
    dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
    omega
  exact ⟨by omega, hbits, h48, le_trans (pbSer_pre_time_le w 1568 c) h48⟩

/-- **Kind-0 (`authQueryKind t = 0`) `handlePost` response bit-length & serializer time bound.** -/
theorem auShcr_resp_tS_post_kind0 (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    {s : (canonAuShcrR2 S b w hw0).σ.denote} {t : AuthQuery S} (hk : authQueryKind t = 0)
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hEc : L_ecPk ≤ 29127) (hKemPk : L_kemPk ≤ 29127)
    {v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 25000000 ∧
      5 + (authRSer w []).time v.1 + 5 ≤ (canonAuthHeadlineFuels S b n).shcrTSO := by
  have hnd := canonAuShcr_noDhSecrets_handlePost S b hw0 (auShcrAns w hw0) s ((authCodec S).qenc t)
    v hv
  dsimp only [canonAuShcrR2, reSampR2, canonAuthPrimR2, mapQueryRed2, clampIn2,
    shcrAuth1KeyKindProgH] at s v hv
  have hlen := shcrRespOK_encode_le t (gsupp_handlePost_kind0_resp (S := S) (b := b) hw0 hk hs hEc hKemPk hv)
  exact ⟨hnd, hlen, (shcr_authRSer_tS_le (w := w) t (shcrTSO_ge_bound S b n) ⟨hnd, hlen⟩).2⟩

/-- **Kind-1 (`authQueryKind t = 1`) `handlePost` tight response bit-length (`≤ 3000`) & serializer
time bound (`≤ 200000` and `≤ F.shcrTSO`).** -/
theorem auShcr_resp_tS_post_kind1 (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    {s : (canonAuShcrR2 S b w hw0).σ.denote} {t : AuthQuery S} (hk : authQueryKind t = 1)
    {L_key m hBnd : ℕ} (hAvl : RoBothAvlInv L_key m hBnd s.2)
    {v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 3000 ∧
      5 + (authRSer w []).time v.1 + 5 ≤ 200000 ∧
      5 + (authRSer w []).time v.1 + 5 ≤ (canonAuthHeadlineFuels S b n).shcrTSO := by
  have hv := mem_gsupp_ansG_of_auShcrAns hw0 hv
  have hnd := canonAuShcr_noDhSecrets_handlePost S b hw0 (ansG hw0 shcrCapG) s ((authCodec S).qenc t)
    v hv
  dsimp only [canonAuShcrR2, reSampR2, canonAuthPrimR2, mapQueryRed2, clampIn2,
    shcrAuth1KeyKindProgH] at s v hv
  have hk1 := gsupp_handlePost_kind1_resp (S := S) (b := b) hw0 hk hAvl hv
  have hlen3k := shcrRespKind1OK_encode_le t hk1
  have h200k : 64 * 3000 + 5010 ≤ 200000 := by decide
  have ht200k := (shcr_authRSer_tS_le (w := w) t h200k ⟨hnd, hlen3k⟩).2
  have htTSO : 200000 ≤ (canonAuthHeadlineFuels S b n).shcrTSO :=
    le_trans (by decide : 200000 ≤ 64 * 25000000 + 5010) (shcrTSO_ge_bound S b n)
  exact ⟨hnd, hlen3k, ht200k, le_trans ht200k htTSO⟩

/-- **Unified all-kinds `handlePost` response bit-length & serializer time bound** from
`RoBothAvlInv` + `ShcrStKeyBounds`. -/
theorem auShcr_resp_tS_post_avl (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    {s : (canonAuShcrR2 S b w hw0).σ.denote} {t : AuthQuery S}
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt L_key m hBnd : ℕ}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt s.1)
    (hAvl : RoBothAvlInv L_key m hBnd s.2)
    (hEc : L_ecPk ≤ 29127) (hKemPk : L_kemPk ≤ 29127)
    {v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 25000000 ∧
      5 + (authRSer w []).time v.1 + 5 ≤ (canonAuthHeadlineFuels S b n).shcrTSO := by
  rcases authQueryKind_zero_or_one t with hk | hk
  · exact auShcr_resp_tS_post_kind0 S b hw0 hk hs hEc hKemPk hv
  · obtain ⟨hnd, hlen, _, ht⟩ := auShcr_resp_tS_post_kind1 S b hw0 hk hAvl hv
    exact ⟨hnd, hlen.trans (by decide), ht⟩

/-- **Unified all-kinds `handlePost` response bit-length & serializer time bound** directly from
`ShcrFitsStInv` + `ShcrStKeyBounds 14563 29127 29127` (`auShcrReach₂` components). -/
theorem auShcr_resp_tS_post (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w)
    {s : (canonAuShcrR2 S b w hw0).σ.denote} {t : AuthQuery S}
    {B_A L_key c0 c1 L_roKey L_rtKey L_rrCt : ℕ}
    (hFits : ShcrFitsStInv S b n B_A L_key c0 c1 s)
    (hs : ShcrStKeyBounds 14563 29127 29127 L_roKey L_rtKey L_rrCt s.1)
    {v : (authCodec S).R.denote × (canonAuShcrR2 S b w hw0).σ.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    NoDhSecretsAuth v.1 ∧
      (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 25000000 ∧
      5 + (authRSer w []).time v.1 + 5 ≤ (canonAuthHeadlineFuels S b n).shcrTSO :=
  auShcr_resp_tS_post_avl S b hw0 hs hFits.2.avl_ok (by decide) le_rfl hv

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrRespLen
