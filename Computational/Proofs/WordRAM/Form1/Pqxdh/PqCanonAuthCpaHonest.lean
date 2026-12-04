/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonestQ -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge

/-!
# `PQ-AU-RES-cpa` (`#9`) Honest-Run State Invariants & Top-Level Exports (`PqCanonAuthCpaHonest`)
Untrusted proof module (`Computational/Proofs/`, `std3` axioms only). Proves 2-stage honest-run
state/pause invariants (`CpaHonestStTop`, `CpaHonestPauseTop`) and phase preservation across
`init`, `chDone`, `handlePre`, `resume`, and `handlePost` of `canonAuCpaR2 S b w hw`.
-/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonest

open Classical (propDecidable)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes PreKeyMsg QueryBudget Setup authMaxAdLen authMaxMsgLen
  authMaxWireLen kyberCtLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (B U32 authRT bundleV pqPrimIface pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext RSF aNone aRecvHonest aRecvUnfresh
  aSendFresh aSendUnfresh ahsBase ahsUpd ahsfHybrid ahsfUpd asOpkEntries asPrincipals asRoCache
  asRootRoCache asSpkBundles authHybridStateFixedTy authHybridStateTy authMkSaltCacheTy authRespTy
  authStateTy bindV caseSumV corruptFixedB drKeyTy eCaseOpt eMap emptyAuthHybridStFixedE
  fhstSetBase findMV genOpkFixedB genSpkFixedB handshakeHdrTy hdMk iasMk idealAuthSessionTy
  idealShadowTy initPrin1KeyFixedB letV litB nat3Eq natEq natLt oeUpd opkEntryTy p8PeerTy pmMk
  preKeyMsgTy principalEntryTy queryPrim recvQTy registerFixedB samplePrim sendQTy sessionIdTy
  spkBundleEntryTy v)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (cpaInitC cpaPayloadTy cpaResumeHC
  cpaSlotSendResTy cpaStTy defaultMsgKeysE finishCpaHC getDBytes iasMsgPlainE widenMsgW
  widenMsgW_eval)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim authQenc_eq compRename embedCtx
  embedEnv embedTy embedVal embedVal_projVal exprRename_eval mapComp mapExpr mapExpr_eval projVal
  projVal_embedVal tlAuthPrim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aRootKdfAtomicE authFixedAtomicTy authFixedShadowStTy authRecvQAtomicTy
  authRespAtomicTy authSendQAtomicTy corruptFixedKB dispatchAuthQ fixedRoCacheE fixedRootRoCacheE
  fixedSetRoCacheE fixedSetRootRoCacheE genOpkFixedKB genSpkFixedKB initPrin1KeyFixedKB liftExpr1
  liftExpr2 registerFixedKB roAvlTy roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy
  roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC roShadowStepC syncFixedShadowRespC
  syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shPostRen shPreRen shadowArmC shadowBind2C shadowBindC shadowInitC skipShadowRen)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH
  (cpaRecvKC cpaSendSlotKB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH cpaBaseArmC cpaKindHandlePostC cpaKindHandlePreC cpaKindInitC
   cpaKindResumeC cpaRebuildE cpaRecvArmC liftAuthPrim1 shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimR2
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (cpaH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCpaR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CpaIn₂Honest cpaChOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHoles (cpa_chCD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32 RoAvlInv
  RoBothAvlInv RoRootAvlInv roBothAvlInv_empty roRootShadowStepC_preserves roShadowStepC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (authQ_send_recv_short
  gsupp_shadowArmC gsupp_shadowBind2C)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegacyBridge (mem_gsupp_liftAuthPrim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegDomShort LegWP legWP_sound
  legWP_triv_of_noVarLen pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase (CkBaseInv CkFhstInv HonestPrimAns
  OpkEntryOK RespFit ckBaseInv_ahsUpd ckBaseInv_stUpd drKey32_to_bytes32 encode_rdec_le_of_respFit
  eval_ahsBase eval_ahsfHybrid eval_asOpkEntries eval_asPrincipals eval_asRoCache
  eval_asRootRoCache eval_asSpkBundles eval_bytesLen eval_hdrKemCt eval_natEq eval_peIkAPk
  eval_pkmAeadCt eval_pkmHdr eval_pkmPqRatchetMsg eval_v_refl eval_v_step gsupp_canonAuCk_subset
  honest_aeadDec honest_aeadEnc honest_chainKdfNext honest_kemDecaps honest_kemEncaps
  honest_kemKeyGen honest_sigSign honest_spqrInitSend honest_x25519Base iasCk11V iasDrKeyV iasRk1V
  legWP_bindV_triv legWP_caseOptV legWP_caseSumV legWP_hkdfRoC_bytes legWP_ite legWP_letE
  legWP_letU legWP_letas legWP_query legWP_rootRoC_bytes legWP_sample roListV rootListV
  syncRoBothC_preserves_ex)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonestQ (CpaSt auCpaJ)

attribute [local instance] propDecidable

/-! ## 1. CPA-Specific State & Payload Invariants + `LegWP` Helpers -/

section HonestStateAndLegWP

private abbrev iasMsgPlainV (s : idealAuthSessionTy.denote) : Bytes :=
  s.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private def CpaShadowInv (sh : idealShadowTy.denote) : Prop :=
  ∀ p ∈ sh, (iasMsgPlainV p.1).length = 0 ∧
    DrKeyBytes32 (iasDrKeyV p.1) ∧ (iasRk1V p.1).length ≤ 32 ∧ (iasCk11V p.1).length ≤ 32

private def CpaHonestSt (s : CpaSt.denote) : Prop :=
  CkFhstInv (projVal authHybridStateFixedTy s.1.1.2.2) ∧
  CpaShadowInv (projVal idealShadowTy s.2) ∧
  (∃ L m hBnd, RoBothAvlInv L m hBnd s.1.2)

private def CpaPayloadInv {S : Setup} (q : AuthQuery S) (ch : Bytes × Bytes × Bytes)
    (pl : cpaPayloadTy.denote) : Prop :=
  let uE := pl.2.1; let m01 := pl.2.2.2.2.1; let keys6 := pl.2.2.2.2.2.1
  let drKey := pl.2.2.2.2.2.2.1; let rks4 := pl.2.2.2.2.2.2.2.1
  let pqMsg := pl.2.2.2.2.2.2.2.2.2.1
  let roC := pl.2.2.2.2.2.2.2.2.2.2.2.2.1; let rootC := pl.2.2.2.2.2.2.2.2.2.2.2.2.2
  ((∃ u i bu, q = .sendOPK u i bu m01.1 m01.2) ∨
    (∃ u i bu, q = .sendNoOPK u i bu m01.1 m01.2)) ∧
  ch.2 = m01 ∧ m01.1.length = m01.2.length ∧
  uE.2.1.length ≤ 32 ∧ keys6.2.1.length ≤ 32 ∧ keys6.2.2.2.1.length ≤ 1568 ∧
  keys6.2.2.2.2.2.length ≤ 32 ∧ pqMsg.length ≤ 8192 ∧
  DrKeyBytes32 drKey ∧ rks4.1.length ≤ 32 ∧ rks4.2.2.2.length ≤ 32 ∧
  (∀ e ∈ roC, DrKeyBytes32 e.2) ∧ (∀ e ∈ rootC, Pair32Bytes32 e.2)

private def CpaHonestPause {S : Setup} (q : AuthQuery S) (ch : Bytes × Bytes × Bytes)
    (pv : (embedTy cpaPayloadTy).denote) (s : CpaSt.denote) : Prop :=
  CpaHonestSt s ∧ CpaPayloadInv q ch (projVal cpaPayloadTy pv)

private theorem eval_iasMsgPlainE {Γ : List (Ty pqSig)}
    (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) :
    (iasMsgPlainE s).eval ρ = iasMsgPlainV (s.eval ρ) := rfl

private theorem opkEntries_mark_ok {Γ : List (Ty pqSig)} (K : ℕ)
    (opks : Expr pqxdhOps Γ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (kjoE : Expr pqxdhOps (Ty.prod (Ty.prod .nat (.prod .nat .nat)) opkEntryTy :: Γ)
      (.prod .nat (.prod .nat .nat)))
    (ρ : Env Γ) (hO : ∀ x ∈ opks.eval ρ, OpkEntryOK x.2) :
    ∀ x ∈ (eMap K opks fun e =>
      .ite (nat3Eq (.fst (v e)) kjoE)
        (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .bool true))) (v e)).eval ρ,
      OpkEntryOK x.2 := by
  intro x hx; simp only [eMap, Expr.eval, eval_v_refl, Env.get, List.mem_map] at hx
  obtain ⟨e0, he0, rfl⟩ := hx; have h0 := hO e0 (List.mem_of_mem_take he0)
  split_ifs <;> exact ⟨h0.1, h0.2⟩

private theorem ckFhstInv_fhstSetBase {Γ : List (Ty pqSig)}
    (fhst : Expr pqxdhOps Γ authHybridStateFixedTy) (base' : Expr pqxdhOps Γ authStateTy)
    (ρ : Env Γ) (hb : CkBaseInv (base'.eval ρ)) :
    CkFhstInv ((fhstSetBase fhst base').eval ρ) := hb

private theorem ckFhstInv_empty {Γ : List (Ty pqSig)} (bE : Expr pqxdhOps Γ .bool) (ρ : Env Γ) :
    CkFhstInv ((emptyAuthHybridStFixedE bE).eval ρ) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem ckFhstInv_ahsfMk_ahsUpd {Γ : List (Ty pqSig)}
    {hst : Expr pqxdhOps Γ authHybridStateTy} {base : Expr pqxdhOps Γ authStateTy}
    {initR recvR idealS rc cache} {ρ : Env Γ} (hb : CkBaseInv (base.eval ρ)) :
    CkFhstInv ((_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.ahsfMk
      (ahsUpd hst base initR recvR idealS) rc cache).eval ρ) := hb

private theorem ckFhstInv_ahsfUpd {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ authHybridStateFixedTy) (hst : Expr pqxdhOps Γ authHybridStateTy)
    (rc : Expr pqxdhOps Γ .nat) (cache : Expr pqxdhOps Γ authMkSaltCacheTy) (ρ : Env Γ)
    (hb : CkBaseInv (hst.eval ρ).1) : CkFhstInv ((ahsfUpd e hst rc cache).eval ρ) := hb

private theorem legWP_ret_pair {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e₁ : Expr pqxdhOps Γ a} {e₂ : Expr pqxdhOps Γ b} {ρ : Env Γ}
    {P₁ : a.denote → Prop} {P₂ : b.denote → Prop} (h₁ : P₁ (e₁.eval ρ)) (h₂ : P₂ (e₂.eval ρ)) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (.ret (.pair e₁ e₂)) ρ
      (fun p => P₁ p.1 ∧ P₂ p.2) := ⟨h₁, h₂⟩

private theorem legWP_letP_ite_true {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e₁ e₂ : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} (Q : a.denote → Prop) {P : b.denote → Prop} (hq : Q (e₁.eval ρ))
    (hk : ∀ x : a.denote, Q x →
      LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (letV (if true then e₁ else e₂) k) ρ P := by
  simp only [↓reduceIte]; exact hk (e₁.eval ρ) hq

private theorem legWP_letP_ite_false {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e₁ e₂ : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} (Q : a.denote → Prop) {P : b.denote → Prop} (hq : Q (e₂.eval ρ))
    (hk : ∀ x : a.denote, Q x →
      LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (letV (if false then e₁ else e₂) k) ρ P := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact hk (e₂.eval ρ) hq

private theorem legWP_letP {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {Q : a.denote → Prop} {P : b.denote → Prop} (hq : Q (e.eval ρ))
    (hk : ∀ x : a.denote, Q x →
      LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (letV e k) ρ P := hk (e.eval ρ) hq

private theorem legWP_bindV {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface Γ a}
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b}
    {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) c ρ R)
    (hk : ∀ x : a.denote, R x →
      LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons x ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (bindV c k) ρ P :=
  LegWP.mono c hk hc

private theorem legWP_findMV {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {τ b : Ty pqSig}
    (K : ℕ) (xs : Expr pqxdhOps Γ (.list τ))
    (p : Var (τ :: Γ) τ → Comp pqxdhOps pqPrimIface (τ :: Γ) .bool)
    {k : Var (.opt τ :: Γ) (.opt τ) → Comp pqxdhOps pqPrimIface (.opt τ :: Γ) b}
    {ρ : Env Γ} (R : Option τ.denote → Prop) {P : b.denote → Prop}
    (hp : ∀ x ∈ xs.eval ρ, LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c)
      (p .zero) (.cons x ρ) (fun _ => True))
    (hNone : R none) (hSome : ∀ x ∈ xs.eval ρ, R (some x))
    (hk : ∀ m : Option τ.denote, R m →
      LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (k .zero) (.cons m ρ) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) (bindV (findMV K xs p) k) ρ P :=
  LegWP.mono (findMV K xs p) hk ⟨hp, hNone, hSome⟩

private theorem legWP_false_id {B_s B_p B_c : ℕ} {Γ : List (Ty pqSig)} {b : Ty pqSig}
    {f : Comp pqxdhOps pqPrimIface Γ b → Comp pqxdhOps pqPrimIface Γ b}
    {c : Comp pqxdhOps pqPrimIface Γ b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c) c ρ P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort B_s B_p B_c)
      ((if false = true then f else id) c) ρ P := h

private theorem hdrFit_hdMk {Γ : List (Ty pqSig)}
    (ikA ekA : Expr pqxdhOps Γ (B 32)) (spkId : Expr pqxdhOps Γ U32)
    (opkId? : Expr pqxdhOps Γ (.opt U32)) (pqspkId : Expr pqxdhOps Γ U32)
    (kemCt : Expr pqxdhOps Γ (B 1568)) (ρ : Env Γ)
    (hik : (ikA.eval ρ).length ≤ 32) (hek : (ekA.eval ρ).length ≤ 32)
    (hkem : (kemCt.eval ρ).length ≤ 1568) :
    let h := (hdMk ikA ekA spkId opkId? pqspkId kemCt).eval ρ
    h.1.length ≤ 32 ∧ h.2.1.length ≤ 32 ∧ h.2.2.2.2.2.length ≤ 1568 := ⟨hik, hek, hkem⟩

private theorem pmFit_pmMk {Γ : List (Ty pqSig)} {L : ℕ}
    (hdr : Expr pqxdhOps Γ handshakeHdrTy) (eph : Expr pqxdhOps Γ (B 32))
    (pq ct : Expr pqxdhOps Γ (B authMaxWireLen)) (ρ : Env Γ)
    (hhdr : (hdr.eval ρ).1.length ≤ 32 ∧ (hdr.eval ρ).2.1.length ≤ 32 ∧
      (hdr.eval ρ).2.2.2.2.2.length ≤ 1568)
    (heph : (eph.eval ρ).length ≤ 32) (hpq : (pq.eval ρ).length ≤ 8192)
    (hct : (ct.eval ρ).length ≤ L) :
    let wm := (pmMk hdr eph pq ct).eval ρ
    wm.1.1.length ≤ 32 ∧ wm.1.2.1.length ≤ 32 ∧ wm.1.2.2.2.2.2.length ≤ 1568 ∧
    wm.2.1.length ≤ 32 ∧ wm.2.2.1.length ≤ 8192 ∧ wm.2.2.2.length ≤ L :=
  ⟨hhdr.1, hhdr.2.1, hhdr.2.2, heph, hpq, hct⟩

private theorem respFit_send_ite {S : Setup} {Γ : List (Ty pqSig)} (q : AuthQuery S)
    {m0 m1 : Bytes}
    (hq : (∃ u i bu, q = .sendOPK u i bu m0 m1) ∨ (∃ u i bu, q = .sendNoOPK u i bu m0 m1))
    (hmEq : m0.length = m1.length)
    (cond : Expr pqxdhOps Γ .bool) (dk : Expr pqxdhOps Γ drKeyTy)
    (rk ck : Expr pqxdhOps Γ (B 32)) (wm : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ)
    (hdk : DrKeyBytes32 (dk.eval ρ)) (hrk : (rk.eval ρ).length ≤ 32)
    (hck : (ck.eval ρ).length ≤ 32)
    (hwm : (wm.eval ρ).1.1.length ≤ 32 ∧ (wm.eval ρ).1.2.1.length ≤ 32 ∧
      (wm.eval ρ).1.2.2.2.2.2.length ≤ 1568 ∧ (wm.eval ρ).2.1.length ≤ 32 ∧
      (wm.eval ρ).2.2.1.length ≤ 8192 ∧ (wm.eval ρ).2.2.2.length ≤ m0.length + 24) :
    RespFit q ((Expr.ite cond (aSendFresh wm) (aSendUnfresh dk rk ck wm)).eval ρ) := by
  dsimp only [Expr.eval]; cases cond.eval ρ <;>
    rcases hq with ⟨u, i, bu', rfl⟩ | ⟨u, i, bu', rfl⟩
  · exact ⟨hmEq, hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hwm.1, hwm.2.1, hwm.2.2.1,
      hwm.2.2.2.1, hwm.2.2.2.2.1, hwm.2.2.2.2.2⟩
  · exact ⟨hmEq, hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hwm.1, hwm.2.1, hwm.2.2.1,
      hwm.2.2.2.1, hwm.2.2.2.2.1, hwm.2.2.2.2.2⟩
  · exact ⟨hmEq, hwm.1, hwm.2.1, hwm.2.2.1, hwm.2.2.2.1, hwm.2.2.2.2.1, hwm.2.2.2.2.2⟩
  · exact ⟨hmEq, hwm.1, hwm.2.1, hwm.2.2.1, hwm.2.2.2.1, hwm.2.2.2.2.1, hwm.2.2.2.2.2⟩

private theorem respFit_recv_caseOpt {S : Setup} {τ : Ty pqSig} {Γ : List (Ty pqSig)}
    (q : AuthQuery S) (msg0 : PreKeyMsg)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (optE : Expr pqxdhOps Γ (.opt τ)) (dk : Expr pqxdhOps Γ drKeyTy)
    (rk ck : Expr pqxdhOps Γ (B 32)) (pt : Expr pqxdhOps Γ (B authMaxWireLen)) (ρ : Env Γ)
    (hkem : msg0.hdr.kemCt.length = kyberCtLen)
    (hdk : DrKeyBytes32 (dk.eval ρ)) (hrk : (rk.eval ρ).length ≤ 32)
    (hck : (ck.eval ρ).length ≤ 32) (hpt : (pt.eval ρ).length ≤ msg0.aeadCt.length) :
    RespFit q ((eCaseOpt optE (aRecvUnfresh dk rk ck pt) fun _ => aRecvHonest).eval ρ) := by
  dsimp only [eCaseOpt, Expr.eval]; cases optE.eval ρ
  · rcases hq with ⟨u, j, o, rfl⟩ | ⟨u, j, l, rfl⟩ <;> exact ⟨hkem, hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hpt⟩
  · trivial

private theorem cpaShadowInv_ite_cons {Γ : List (Ty pqSig)}
    (cond : Expr pqxdhOps Γ .bool) (sid : Expr pqxdhOps Γ sessionIdTy)
    (ikA peerIk peerSpk : Expr pqxdhOps Γ (B 32)) (peerOpk? : Expr pqxdhOps Γ (.opt (B 32)))
    (ekA : Expr pqxdhOps Γ (B 32)) (peerPqspk kemCt : Expr pqxdhOps Γ (B 1568))
    (ephA : Expr pqxdhOps Γ (B 32)) (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen)) (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen)) (drKey : Expr pqxdhOps Γ drKeyTy)
    (rk1 ck1_0 mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (peerE : Expr pqxdhOps Γ p8PeerTy) (shE : Expr pqxdhOps Γ idealShadowTy) (ρ : Env Γ)
    (hSh : CpaShadowInv (shE.eval ρ)) (hdk : DrKeyBytes32 (drKey.eval ρ))
    (hrk : (rk1.eval ρ).length ≤ 32) (hck : (ck1_1.eval ρ).length ≤ 32) :
    CpaShadowInv ((Expr.ite cond (.cons (.pair (iasMk sid ikA peerIk peerSpk peerOpk? ekA
        peerPqspk kemCt ephA spqrSalt? pqMsg ad aeadCt (litB authMaxMsgLen []) drKey
        rk1 ck1_0 mkSeed ck1_1 defaultMsgKeysE) peerE) shE) shE).eval ρ) := by
  dsimp only [Expr.eval]; cases cond.eval ρ
  · exact hSh
  · intro ep hep; rcases List.mem_cons.mp hep with rfl | hmem <;> [exact ⟨rfl, hdk, hrk, hck⟩; exact hSh ep hmem]

private theorem legWP_finishCpaHC {S : Setup} {n : ℕ} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    {fhst : Var Γ₁ authHybridStateFixedTy} {sh : Var Γ₂ idealShadowTy}
    {fresh isIdeal : Expr pqxdhOps Δ .bool}
    {p : Expr pqxdhOps Δ cpaPayloadTy} {aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)}
    {inst₁ : Ext Γ₁ Δ} {inst₂ : Ext Γ₂ Δ} {ρ : Env Δ} (q : AuthQuery S) (ch : Bytes × Bytes × Bytes)
    (hFhst : CkFhstInv ((@v Γ₁ Δ _ inst₁ fhst).eval ρ))
    (hSh : CpaShadowInv ((@v Γ₂ Δ _ inst₂ sh).eval ρ))
    (hPl : CpaPayloadInv q ch (p.eval ρ))
    (hCt : (aeadCt.eval ρ).length ≤ (p.eval ρ).2.2.2.2.1.1.length + 24)
    {P : (RSF.denote × idealShadowTy.denote) → Prop}
    (hOut : ∀ out, RespFit q out.1.1 ∧ CkFhstInv out.1.2 ∧ CpaShadowInv out.2 → P out) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (@finishCpaHC Γ₁ Γ₂ Δ fhst sh fresh isIdeal p aeadCt inst₁ inst₂) ρ P := by
  obtain ⟨hq, _, hmEq, hikA, hekA, hkemCt, hephA, hpqMsg, hdk, hrk, hck, hro, hrt⟩ := hPl
  unfold finishCpaHC
  set fhst0 := (v fhst).eval ρ; set ct0 := aeadCt.eval ρ; set fr0 := fresh.eval ρ; set id0 := isIdeal.eval ρ
  refine legWP_letE fun a0 ha0 => ?_
  have ha0' : a0 = (fr0, (id0, (p.eval ρ, ct0))) := ha0
  rcases hpl0 : p.eval ρ with ⟨sid, uE, pp, bu, ⟨m0, m1⟩,
    ⟨ekASk, ekAPk, ss, kemCt, ephASk, ephAPk⟩,
    drKey, ⟨rk1, ck1_0, mkSeed, ck1_1⟩, spqrSalt?, pqMsg, ad, prov, roC, rootC⟩
  rw [hpl0] at ha0' hq hmEq hikA hekA hkemCt hephA hpqMsg hdk hrk hck hro hrt hCt
  dsimp only at hq hmEq hikA hekA hkemCt hephA hpqMsg hdk hrk hck hro hrt hCt
  refine legWP_letas fr0 (by simp only [ha0', Expr.eval, eval_v_refl, Env.get]) <|
    legWP_letas id0 (by simp only [ha0', Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas (sid, uE, pp, bu, (m0, m1), (ekASk, ekAPk, ss, kemCt, ephASk, ephAPk),
      drKey, (rk1, ck1_0, mkSeed, ck1_1), spqrSalt?, pqMsg, ad, prov, roC, rootC)
      (by simp only [ha0', Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ct0 (by simp only [ha0', Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas fhst0.1 (by simp only [fhst0, eval_ahsfHybrid, eval_v_step]) <|
    legWP_letas fhst0.1.1 (by simp only [eval_ahsBase, eval_v_refl, Env.get]) <|
    legWP_letas sid (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas uE (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas pp (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas bu (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas (m0, m1) (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas (ekASk, ekAPk, ss, kemCt, ephASk, ephAPk)
      (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas drKey (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas (rk1, ck1_0, mkSeed, ck1_1)
      (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas spqrSalt? (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas pqMsg (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ad (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas prov (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas roC (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas rootC (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ekASk (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ekAPk (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ss (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas kemCt (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ephASk (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ephAPk (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas rk1 (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ck1_0 (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas mkSeed (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas ck1_1 (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) ?_
  refine legWP_letP (a := handshakeHdrTy)
    (Q := fun h => h.1.length ≤ 32 ∧ h.2.1.length ≤ 32 ∧ h.2.2.2.2.2.length ≤ 1568)
    (hdrFit_hdMk _ _ _ _ _ _ _ (by simpa [Env.get] using hikA)
      (by simpa [Env.get] using hekA) (by simpa [Env.get] using hkemCt)) fun hdr hhdr =>
    legWP_letP (a := preKeyMsgTy)
      (Q := fun wm => wm.1.1.length ≤ 32 ∧ wm.1.2.1.length ≤ 32 ∧
        wm.1.2.2.2.2.2.length ≤ 1568 ∧ wm.2.1.length ≤ 32 ∧
        wm.2.2.1.length ≤ 8192 ∧ wm.2.2.2.length ≤ m0.length + 24)
      (pmFit_pmMk _ _ _ _ _ (by simpa [Env.get] using hhdr) (by simpa [Env.get] using hephA)
        (by simpa [Env.get] using hpqMsg) (by simpa [Env.get] using hCt)) fun wireMsg hwm =>
      legWP_letU fun _ => legWP_letU fun _ =>
      legWP_query .pow8 trivial fun _ _ => legWP_query .pow8 trivial fun _ _ =>
      legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ =>
      legWP_letP (a := idealShadowTy) (Q := CpaShadowInv)
        (cpaShadowInv_ite_cons _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [Env.get] using hSh) (by simpa [Env.get] using hdk)
          (by simpa [Env.get] using hrk) (by simpa [Env.get] using hck)) fun sh' hSh' =>
      legWP_letP (a := authHybridStateTy) (Q := fun h => CkBaseInv h.1)
        (ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simpa [Env.get] using hFhst.prin_ok) (by simpa [Env.get] using hFhst.spk_ok)
          (by simpa [Env.get] using hFhst.opk_ok) (by simpa [Env.get] using hro)
          (by simpa [Env.get] using hrt))) fun hst' hhst' =>
      legWP_letP (a := authRespTy) (Q := RespFit q)
        (respFit_send_ite q hq hmEq _ _ _ _ _ _ (by simpa [Env.get] using hdk)
          (by simpa [Env.get] using hrk) (by simpa [Env.get] using hck)
          (by simpa [Env.get] using hwm)) fun resp hresp =>
      hOut _ ⟨by simpa [Expr.eval, Env.get] using hresp,
        ckFhstInv_ahsfUpd _ _ _ _ _ (by simpa [Env.get] using hhst'),
        by simpa [Expr.eval, Env.get] using hSh'⟩

set_option linter.style.haveILetI false in
private theorem legWP_sendFresh_tail {S : Setup} {n : ℕ} {allowPause : Bool}
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List (Ty pqSig)}
    {fhst : Var Γ₁ authHybridStateFixedTy} {sh : Var Γ₂ idealShadowTy}
    {idx : Var Γ₃ .nat} {ns : Var Γ₄ .nat}
    {m0 : Var Γ₅ (B authMaxMsgLen)} {m1 : Var Γ₆ (B authMaxMsgLen)}
    {ad : Var Γ₇ (B 8318)} {pl : Var Γ₈ cpaPayloadTy}
    {i₁ : Ext Γ₁ Δ} {i₂ : Ext Γ₂ Δ} {i₃ : Ext Γ₃ Δ} {i₄ : Ext Γ₄ Δ}
    {i₅ : Ext Γ₅ Δ} {i₆ : Ext Γ₆ Δ} {i₇ : Ext Γ₇ Δ} {i₈ : Ext Γ₈ Δ}
    {ρ : Env Δ} (q : AuthQuery S)
    (hm0_9 : 9 * ((@v _ _ _ i₅ m0).eval ρ).length ≤ n)
    (hm1_9 : 9 * ((@v _ _ _ i₆ m1).eval ρ).length ≤ n)
    (hmEq : ((@v _ _ _ i₅ m0).eval ρ).length = ((@v _ _ _ i₆ m1).eval ρ).length)
    (hPlM0 : ((@v _ _ _ i₈ pl).eval ρ).2.2.2.2.1.1 = (@v _ _ _ i₅ m0).eval ρ)
    (hFhst : CkFhstInv ((@v _ _ _ i₁ fhst).eval ρ))
    (hSh : CpaShadowInv ((@v _ _ _ i₂ sh).eval ρ))
    (hPlInv : CpaPayloadInv q
      ((@v _ _ _ i₇ ad).eval ρ, ((@v _ _ _ i₅ m0).eval ρ, (@v _ _ _ i₆ m1).eval ρ))
      ((@v _ _ _ i₈ pl).eval ρ)) :
    letI := i₁; letI := i₂; letI := i₃; letI := i₄
    letI := i₅; letI := i₆; letI := i₇; letI := i₈
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.ite (natLt (v ns) (v idx)) (v m0) (v m1)) fun msgPlain =>
       (if allowPause then
          .ite (natEq (v ns) (v idx))
            (.ret (.pair (.inr (.pair (.pair (v ad) (.pair (v m0) (v m1)))
              (.pair (v pl) (.pair (v ns) (v fhst))))) (v sh)))
        else id) <|
       bindV (samplePrim .msgKeys80) fun mks =>
       bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
         (.pair (v mks) (.pair (v ad) (v msgPlain)))) fun aeadCt =>
       bindV (finishCpaHC fhst sh (.bool true) (.bool true) (v pl) (v aeadCt)) fun res =>
       .ret (.pair (.inl (.pair (.fst (.fst (v res))) (.pair (.add (v ns) (.nat 1)) (.snd (.fst (v res))))))
         (.snd (v res))))
      ρ
      (fun (rs : cpaSlotSendResTy.denote × idealShadowTy.denote) =>
        match rs.1 with
        | .inl (resp, _, fhst') => RespFit q resp ∧ CkFhstInv fhst' ∧ CpaShadowInv rs.2
        | .inr (ch', pl', _, fhst') =>
            allowPause = true ∧ cpaChOK n ch' ∧ CpaPayloadInv q ch' pl' ∧
            CkFhstInv fhst' ∧ CpaShadowInv rs.2) := by
  letI := i₁; letI := i₂; letI := i₃; letI := i₄
  letI := i₅; letI := i₆; letI := i₇; letI := i₈
  refine legWP_letE fun msgPlain hmp => ?_
  have hmpEq : msgPlain.length = ((@v _ _ _ i₅ m0).eval ρ).length := by
    rw [hmp]; dsimp only [Expr.eval]; split_ifs <;> omega
  have hmpLen : msgPlain.length ≤ n := by omega
  have hTail : LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (bindV (samplePrim .msgKeys80) fun mks =>
       bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
         (.pair (v mks) (.pair (v ad) (v (.zero : Var (B authMaxMsgLen :: Δ) _))))) fun aeadCt =>
       bindV (finishCpaHC fhst sh (.bool true) (.bool true) (v pl) (v aeadCt)) fun res =>
       .ret (.pair (.inl (.pair (.fst (.fst (v res))) (.pair (.add (v ns) (.nat 1)) (.snd (.fst (v res))))))
         (.snd (v res)))) (.cons msgPlain ρ)
      (fun (rs : cpaSlotSendResTy.denote × idealShadowTy.denote) =>
        match rs.1 with
        | .inl (resp, _, fhst') => RespFit q resp ∧ CkFhstInv fhst' ∧ CpaShadowInv rs.2
        | .inr (ch', pl', _, fhst') =>
            allowPause = true ∧ cpaChOK n ch' ∧ CpaPayloadInv q ch' pl' ∧
            CkFhstInv fhst' ∧ CpaShadowInv rs.2) := by
    refine legWP_sample fun _ _ => legWP_query (.aeadEnc 8318 _ _)
      (by simpa [LegDomShort, Expr.eval, Env.get] using hmpLen) fun aeadCt hct => ?_
    have hctLe : aeadCt.length ≤ ((@v _ _ _ i₈ pl).eval ρ).2.2.2.2.1.1.length + 24 := by
      have hc0 := honest_aeadEnc hct; simpa [Expr.eval, Env.get, hmpEq, hPlM0] using hc0
    refine legWP_bindV (a := .prod RSF idealShadowTy)
      (R := fun res => RespFit q res.1.1 ∧ CkFhstInv res.1.2 ∧ CpaShadowInv res.2) ?_
      (fun res hres => ⟨hres.1, hres.2.1, hres.2.2⟩)
    exact legWP_finishCpaHC q
      ((@v _ _ _ i₇ ad).eval ρ, ((@v _ _ _ i₅ m0).eval ρ, (@v _ _ _ i₆ m1).eval ρ))
      (by simpa using hFhst) (by simpa using hSh) (by simpa using hPlInv)
      (by simpa [Env.get] using hctLe) (fun _ h => h)
  cases allowPause with
  | false => exact legWP_false_id hTail
  | true =>
      exact legWP_ite (fun _ => by
        dsimp only [LegWP, Expr.eval]; simp only [eval_v_step]
        exact ⟨trivial, ⟨hm0_9, hm1_9⟩, hPlInv, hFhst, hSh⟩) (fun _ => hTail)

set_option linter.style.haveILetI false in
private theorem legWP_sendUnfresh_tail {S : Setup} {n : ℕ} {allowPause : Bool}
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Γ₉ Δ : List (Ty pqSig)}
    {fhst : Var Γ₁ authHybridStateFixedTy} {sh : Var Γ₂ idealShadowTy}
    {ns : Var Γ₃ .nat} {isIdealSend : Var Γ₄ .bool}
    {mkSeed : Var Γ₅ (B 32)} {spqrSalt? : Var Γ₆ (.opt (B 32))}
    {ad : Var Γ₇ (B 8318)} {m0 : Var Γ₈ (B authMaxMsgLen)}
    {pl : Var Γ₉ cpaPayloadTy}
    {i₁ : Ext Γ₁ Δ} {i₂ : Ext Γ₂ Δ} {i₃ : Ext Γ₃ Δ} {i₄ : Ext Γ₄ Δ} {i₅ : Ext Γ₅ Δ}
    {i₆ : Ext Γ₆ Δ} {i₇ : Ext Γ₇ Δ} {i₈ : Ext Γ₈ Δ} {i₉ : Ext Γ₉ Δ}
    {ρ : Env Δ} (q : AuthQuery S) (ch : Bytes × Bytes × Bytes)
    (hm0 : ((@v _ _ _ i₈ m0).eval ρ).length ≤ n)
    (hPlM0 : ((@v _ _ _ i₉ pl).eval ρ).2.2.2.2.1.1 = (@v _ _ _ i₈ m0).eval ρ)
    (hFhst : CkFhstInv ((@v _ _ _ i₁ fhst).eval ρ))
    (hSh : CpaShadowInv ((@v _ _ _ i₂ sh).eval ρ))
    (hPlInv : CpaPayloadInv q ch ((@v _ _ _ i₉ pl).eval ρ)) :
    letI := i₁; letI := i₂; letI := i₃; letI := i₄; letI := i₅
    letI := i₆; letI := i₇; letI := i₈; letI := i₉
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (bindV (.ite (v isIdealSend) (samplePrim .msgKeys80)
          (queryPrim (.deriveMsgKeys 32) (.pair (v mkSeed) (v spqrSalt?)))) fun mks =>
       bindV (queryPrim (.aeadEnc 8318 authMaxMsgLen authMaxWireLen)
         (.pair (v mks) (.pair (v ad) (v m0)))) fun aeadCt =>
       bindV (finishCpaHC fhst sh (.bool false) (v isIdealSend) (v pl) (v aeadCt)) fun res =>
       .ret (.pair (.inl (.pair (.fst (.fst (v res))) (.pair (v ns) (.snd (.fst (v res))))))
         (.snd (v res))))
      ρ
      (fun (rs : cpaSlotSendResTy.denote × idealShadowTy.denote) =>
        match rs.1 with
        | .inl (resp, _, fhst') => RespFit q resp ∧ CkFhstInv fhst' ∧ CpaShadowInv rs.2
        | .inr (ch', pl', _, fhst') =>
            allowPause = true ∧ cpaChOK n ch' ∧ CpaPayloadInv q ch' pl' ∧
            CkFhstInv fhst' ∧ CpaShadowInv rs.2) := by
  letI := i₁; letI := i₂; letI := i₃; letI := i₄; letI := i₅
  letI := i₆; letI := i₇; letI := i₈; letI := i₉
  refine legWP_bindV_triv _ rfl fun _ => legWP_query (.aeadEnc 8318 _ _)
    (by simpa [LegDomShort, Expr.eval, Env.get] using hm0) fun aeadCt hct => ?_
  have hctLe : aeadCt.length ≤ ((@v _ _ _ i₉ pl).eval ρ).2.2.2.2.1.1.length + 24 := by
    have hc0 := honest_aeadEnc hct; simpa [Expr.eval, Env.get, hPlM0] using hc0
  refine legWP_bindV (a := .prod RSF idealShadowTy)
    (R := fun res => RespFit q res.1.1 ∧ CkFhstInv res.1.2 ∧ CpaShadowInv res.2) ?_
    (fun res hres => ⟨hres.1, hres.2.1, hres.2.2⟩)
  exact legWP_finishCpaHC q ch (by simpa using hFhst) (by simpa using hSh)
    (by simpa using hPlInv) (by simpa [Env.get] using hctLe) (fun _ h => h)

private theorem legWP_cpaSendSlotKB {S : Setup} {K_on K_ro n : ℕ} {opk allowPause : Bool}
    {s0 : cpaStTy.denote} {x0 : sendQTy.denote} {sh0 : idealShadowTy.denote} (q : AuthQuery S)
    (hq : (∃ u i bu, q = .sendOPK u i bu x0.2.2.2.1 x0.2.2.2.2) ∨
      (∃ u i bu, q = .sendNoOPK u i bu x0.2.2.2.1 x0.2.2.2.2))
    (hm0_9 : 9 * x0.2.2.2.1.length ≤ n) (hm1_9 : 9 * x0.2.2.2.2.length ≤ n)
    (hFhst : CkFhstInv s0.2.2) (hSh : CpaShadowInv sh0) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v s)) fun idx =>
       letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst =>
       cpaSendSlotKB S K_on K_ro opk allowPause idx ns fhst x sh)
      (.cons ((s0, x0), sh0) .nil)
      (fun (rs : cpaSlotSendResTy.denote × idealShadowTy.denote) =>
        match rs.1 with
        | .inl (resp, _, fhst') => RespFit q resp ∧ CkFhstInv fhst' ∧ CpaShadowInv rs.2
        | .inr (ch, pl, _, fhst') =>
            allowPause = true ∧ cpaChOK n ch ∧ CpaPayloadInv q ch pl ∧
            CkFhstInv fhst' ∧ CpaShadowInv rs.2) := by
  have hm0 : x0.2.2.2.1.length ≤ n := by omega
  have hNone : RespFit q (aNone.eval .nil) ∧ CkFhstInv s0.2.2 ∧ CpaShadowInv sh0 := ⟨trivial, hFhst, hSh⟩
  refine legWP_letas s0 rfl <| legWP_letas x0 rfl <| legWP_letas sh0 rfl <|
    legWP_letas s0.1 rfl <| legWP_letas s0.2.1 rfl <| legWP_letas s0.2.2 rfl ?_
  unfold cpaSendSlotKB
  refine legWP_letas (.inl (aNone.eval .nil, (s0.2.1, s0.2.2))) rfl <|
    legWP_ite (fun _ => hNone) fun _ =>
    legWP_letas s0.2.2.1 (by simp) <| legWP_letas s0.2.2.1.1 (by simp) <|
    legWP_letas x0.2.2.1 (by simp [Expr.eval]) <|
    legWP_letas x0.2.2.2.1 (by simp [Expr.eval]) <|
    legWP_letas x0.2.2.2.2 (by simp [Expr.eval]) <|
    legWP_letU fun _ => legWP_ite (fun _ => hNone) fun hneLen => ?_
  have hmEq : x0.2.2.2.1.length = x0.2.2.2.2.length := by
    simpa [Expr.eval, Env.get, Bool.not_eq_false', beq_iff_eq] using hneLen
  refine legWP_ite (fun _ => hNone) fun _ => legWP_caseOptV (fun _ => hNone) fun uPair huf => ?_
  have huOK := hFhst.prin_ok uPair (List.mem_of_mem_take (List.mem_of_find?_eq_some huf))
  refine legWP_letas uPair.2 rfl <| legWP_bindV_triv _ rfl fun _ =>
    legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_bindV_triv _ rfl fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_sample fun _ _ => legWP_sample fun _ _ =>
    legWP_sample fun _ _ => legWP_sample fun _ hSpqr =>
    legWP_letU fun _ => legWP_query (.sigVerify 33) trivial fun _ _ =>
    legWP_query (.sigVerify 1569) trivial fun _ _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_query .kemEncaps trivial fun _ henc => legWP_caseOptV (fun _ => hNone) fun sc hsc0 => ?_
  have hsc := honest_kemEncaps henc hsc0
  refine legWP_letas sc.1 rfl <| legWP_letas sc.2 (by simp [Expr.eval]) <|
    legWP_query .x25519Base trivial fun _ hek =>
    legWP_bindV_triv _ rfl fun _ => legWP_bindV_triv _ rfl fun _ => legWP_letU fun _ =>
    legWP_query .x25519 trivial fun _ _ => legWP_query .x25519 trivial fun _ _ =>
    legWP_query .x25519 trivial fun _ _ => legWP_query .x25519 trivial fun _ _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_query .x25519Base trivial fun _ heph =>
    legWP_query .x25519 trivial fun _ _ => ?_
  have hek32 := (honest_x25519Base hek).le; have heph32 := (honest_x25519Base heph).le
  refine legWP_bindV (a := .prod drKeyTy (.list (.prod (B 192) drKeyTy)))
      (R := fun drOut => DrKeyBytes32 drOut.1 ∧ ∀ e ∈ drOut.2, DrKeyBytes32 e.2)
      (legWP_ite (fun _ => legWP_sample fun _ hdk => ⟨drKey32_to_bytes32 hdk, by simpa [Expr.eval, Env.get] using hFhst.ro_ok⟩)
        (fun _ => legWP_hkdfRoC_bytes (by simpa [Expr.eval, Env.get] using hFhst.ro_ok) (fun _ h => h)))
      fun drOut ⟨hdkB, hroC'⟩ => ?_
  refine legWP_letas drOut.1 rfl <| legWP_letas drOut.2 (by simp [Expr.eval]) <|
    legWP_bindV (a := .prod (.prod (B 32) (B 32)) (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))))
      (R := fun rkOut => rkOut.1.1.length ≤ 32 ∧ ∀ e ∈ rkOut.2, Pair32Bytes32 e.2)
      (legWP_ite (fun _ => legWP_sample fun _ hr => legWP_sample fun _ _ =>
          ⟨hr.le, by simpa [Expr.eval, Env.get] using hFhst.root_ok⟩)
        (fun _ => legWP_rootRoC_bytes (by simpa [Expr.eval, Env.get] using hFhst.root_ok) (fun _ h => h)))
      fun rkOut ⟨hrk1, hrtC'⟩ => ?_
  refine legWP_letas rkOut.1.1 rfl <| legWP_letas rkOut.1.2 (by simp [Expr.eval]) <|
    legWP_letas rkOut.2 (by simp [Expr.eval]) <|
    legWP_bindV (a := .prod (B 32) (B 32)) (R := fun mkc => mkc.2.length ≤ 32)
      (legWP_ite (fun _ => legWP_sample fun _ _ => legWP_sample fun _ hcn => hcn.le)
        (fun _ => legWP_query .chainKdfSeed trivial fun _ _ =>
          legWP_query .chainKdfNext trivial fun _ hcn => (honest_chainKdfNext hcn).le))
      fun mkc hck11 => ?_
  refine legWP_letas mkc.1 rfl <| legWP_letas mkc.2 (by simp [Expr.eval]) <|
    legWP_query (.spqrInitSend 32 _) ⟨hdkB.2.2, hSpqr.le⟩ fun _ hsp =>
    legWP_caseOptV (fun _ => hNone) fun sp hsp0 => ?_
  have hpq := honest_spqrInitSend hsp hdkB.2.2 hSpqr.le hsp0
  refine legWP_letas sp.2.1 rfl <| legWP_letas sp.2.2 (by simp [Expr.eval]) <|
    legWP_letU fun ad => legWP_letE fun pl hpl => ?_
  have hPlInv : CpaPayloadInv q (ad, (x0.2.2.2.1, x0.2.2.2.2)) pl := by
    rw [hpl]; simp only [CpaPayloadInv, Expr.eval, eval_v_step, eval_v_refl, Env.get]
    exact ⟨hq, trivial, hmEq, huOK.2.1, hek32, hsc.2.le, heph32, hpq, hdkB, hrk1, hck11, hroC', hrtC'⟩
  have hPlM0 : pl.2.2.2.2.1.1 = x0.2.2.2.1 := by rw [hpl]; simp [Expr.eval]
  exact legWP_ite
    (fun _ => legWP_sendFresh_tail q (by simpa [Env.get] using hm0_9) (by simpa [Env.get] using hm1_9)
      (by simpa [Env.get] using hmEq) (by simpa [Env.get] using hPlM0)
      (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh) (by simpa [Env.get] using hPlInv))
    (fun _ => legWP_sendUnfresh_tail q (ad, (x0.2.2.2.1, x0.2.2.2.2)) (by simpa [Env.get] using hm0)
      (by simpa [Env.get] using hPlM0) (by simpa [Env.get] using hFhst)
      (by simpa [Env.get] using hSh) (by simpa [Env.get] using hPlInv))

private theorem legWP_cpaRecvKC {S : Setup} {K_on K_ro n : ℕ} {opk : Bool}
    {fhst0 : authHybridStateFixedTy.denote} {x0 : recvQTy.denote} {sh0 : idealShadowTy.denote}
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : x0.2.2.2 = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hPqr : msg0.pqRatchetMsg.length ≤ n) (hCt : msg0.aeadCt.length ≤ n)
    (hFhst : CkFhstInv fhst0) (hSh : CpaShadowInv sh0) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.fst (.var .zero))) fun fhst => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       bindV (cpaRecvKC S K_on K_ro opk fhst x sh) fun r => .ret (.pair (v r) (v sh)))
      (.cons ((fhst0, x0), sh0) .nil)
      (fun rs => RespFit q rs.1.1 ∧ CkFhstInv rs.1.2 ∧ CpaShadowInv rs.2) := by
  have hNoneRc : RespFit q (aNone.eval .nil) ∧ CkFhstInv fhst0 := ⟨trivial, hFhst⟩
  refine legWP_letas fhst0 rfl <| legWP_letas x0 rfl <| legWP_letas sh0 rfl <|
    LegWP.mono (cpaRecvKC S K_on K_ro opk _ _ _) (P := fun rsf => RespFit q rsf.1 ∧ CkFhstInv rsf.2)
      (fun r hr => ⟨hr.1, hr.2, hSh⟩) ?_
  unfold cpaRecvKC
  refine legWP_letas fhst0.1 rfl <| legWP_letas fhst0.1.1 (by simp only [eval_ahsBase, eval_v_refl, Env.get]) <|
    legWP_letU fun _ => legWP_letE fun noneRc hnoneRc => ?_
  have hNoneRc' : RespFit q noneRc.1 ∧ CkFhstInv noneRc.2 := by rw [hnoneRc]; exact hNoneRc
  refine legWP_letas (preKeyMsgV msg0) (by simpa only [Expr.eval, eval_v_step, eval_v_refl, Env.get] using hMsg) <|
    legWP_letas (preKeyMsgV msg0).1 (by simp only [eval_pkmHdr, eval_v_refl, Env.get]) <| legWP_letU fun _ =>
    legWP_ite (fun _ => hNoneRc') fun _ => legWP_ite (fun _ => hNoneRc') fun _ =>
    legWP_bindV_triv _ rfl fun _ => legWP_ite (fun _ => hNoneRc') fun _ =>
    legWP_caseOptV (fun _ => hNoneRc') fun _ _ => legWP_caseOptV (fun _ => hNoneRc') fun _ _ =>
    legWP_letU fun _ => legWP_letU fun _ =>
    legWP_bindV_triv _ (by cases opk <;> rfl) fun _ =>
    legWP_caseSumV (fun _ _ => hNoneRc') fun _ _ => legWP_letU fun _ =>
    legWP_query .isCanonical trivial fun _ _ => legWP_query .isCanonical trivial fun _ _ =>
    legWP_ite (fun _ => hNoneRc') fun _ => legWP_query .kemDecaps trivial fun _ hdec =>
    legWP_caseOptV (fun _ => hNoneRc') fun _ hss => ?_
  have hkem : msg0.hdr.kemCt.length = kyberCtLen := by
    have h0 := honest_kemDecaps hdec hss
    simpa only [Expr.eval, eval_hdrKemCt, eval_v_step, eval_v_refl, Env.get, preKeyMsgV, _root_.SignalPqxdh.LegacyCosted.hdrV] using h0
  refine legWP_letU fun _ => legWP_letE fun hstDec hhstDec =>
    legWP_query .x25519 trivial fun _ _ => legWP_query .x25519 trivial fun _ _ =>
    legWP_query .x25519 trivial fun _ _ => legWP_bindV_triv _ rfl fun _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ =>
    legWP_bindV_triv _ rfl fun _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ => ?_
  have hBaseD : CkBaseInv hstDec.1 := by
    rw [hhstDec]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (by simp only [eval_ahsBase, eval_v_step, eval_v_refl, Env.get]; exact hFhst)
  refine legWP_findMV (τ := .prod idealAuthSessionTy p8PeerTy) _ _ _
      (fun m2 => ∀ p, m2 = some p → (iasMsgPlainV p.1).length = 0 ∧
        DrKeyBytes32 (iasDrKeyV p.1) ∧ (iasRk1V p.1).length ≤ 32 ∧ (iasCk11V p.1).length ≤ 32)
      (fun _ _ => legWP_triv_of_noVarLen _ _ _ _ _ _ rfl) (fun _ h => nomatch h)
      (fun p hp _ he => by cases Option.some.inj he; exact hSh p (by simpa only [eval_v_step, eval_v_refl, Env.get] using hp))
      fun m2 hm2 => legWP_letE fun matched? hmatched => ?_
  have hMatchedOK : ∀ s, matched? = some s → (iasMsgPlainV s).length = 0 ∧
      DrKeyBytes32 (iasDrKeyV s) ∧ (iasRk1V s).length ≤ 32 ∧ (iasCk11V s).length ≤ 32 := by
    intro s hs; rw [hmatched] at hs; cases m2 with
    | none => simp [eCaseOpt, Expr.eval] at hs
    | some p => simp only [eCaseOpt, Expr.eval, eval_v_refl, Env.get] at hs; cases Option.some.inj hs; exact hm2 p rfl
  refine legWP_bindV (a := .prod drKeyTy (.list (.prod (B 192) drKeyTy)))
      (R := fun drOut => DrKeyBytes32 drOut.1 ∧ ∀ e ∈ drOut.2, DrKeyBytes32 e.2)
      (legWP_caseOptV
        (fun _ => legWP_ite
          (fun _ => legWP_sample fun _ hdk => ⟨drKey32_to_bytes32 hdk, by simpa only [Expr.eval, eval_asRoCache, eval_v_step, eval_v_refl, Env.get] using hFhst.ro_ok⟩)
          (fun _ => legWP_hkdfRoC_bytes (by simpa only [eval_v_step, eval_v_refl, Env.get] using hFhst.ro_ok) (fun _ h => h)))
        (fun s hs => ⟨(hMatchedOK s (by simpa only [eval_v_step, eval_v_refl, Env.get] using hs)).2.1,
          by simpa only [Expr.eval, eval_asRoCache, eval_v_step, eval_v_refl, Env.get] using hFhst.ro_ok⟩))
      fun drOut ⟨hdkB, hroC'⟩ => ?_
  refine legWP_letas drOut.1 rfl <| legWP_letas drOut.2 (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_query .x25519 trivial fun _ _ => legWP_bindV_triv _ rfl fun _ =>
    legWP_bindV (a := .prod (.prod (B 32) (B 32)) (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))))
      (R := fun rkOut => rkOut.1.1.length ≤ 32 ∧ ∀ e ∈ rkOut.2, Pair32Bytes32 e.2)
      (legWP_caseOptV
        (fun _ => legWP_ite
          (fun _ => legWP_sample fun _ hr => legWP_sample fun _ _ =>
            ⟨hr.le, by simpa only [Expr.eval, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get] using hFhst.root_ok⟩)
          (fun _ => legWP_rootRoC_bytes (by simpa only [eval_v_step, eval_v_refl, Env.get] using hFhst.root_ok) (fun _ h => h)))
        (fun s hs => legWP_ite
          (fun _ => ⟨(hMatchedOK s (by simpa only [eval_v_step, eval_v_refl, Env.get] using hs)).2.2.1,
            by simpa only [Expr.eval, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get] using hFhst.root_ok⟩)
          (fun _ => legWP_sample fun _ hr => legWP_sample fun _ _ =>
            ⟨hr.le, by simpa only [Expr.eval, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get] using hFhst.root_ok⟩)))
      fun rkOut ⟨hrk1, hrtC'⟩ => ?_
  refine legWP_letas rkOut.1.1 rfl <| legWP_letas rkOut.1.2 (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_letas rkOut.2 (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_bindV (a := .prod (B 32) (B 32)) (R := fun mkc => mkc.2.length ≤ 32)
      (legWP_caseOptV
        (fun _ => legWP_ite (fun _ => legWP_sample fun _ _ => legWP_sample fun _ hcn => hcn.le)
          (fun _ => legWP_query .chainKdfSeed trivial fun _ _ =>
            legWP_query .chainKdfNext trivial fun _ hcn => (honest_chainKdfNext hcn).le))
        (fun s hs => legWP_ite
          (fun _ => (hMatchedOK s (by simpa only [eval_v_step, eval_v_refl, Env.get] using hs)).2.2.2)
          (fun _ => legWP_sample fun _ _ => legWP_sample fun _ hcn => hcn.le)))
      fun mkc hck11 => ?_
  refine legWP_letas mkc.1 rfl <| legWP_letas mkc.2 (by simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]) <|
    legWP_query (.spqrInitRecv 32 _)
      ⟨hdkB.2.2, by simpa only [LegDomShort, Expr.eval, eval_pkmPqRatchetMsg, eval_v_step, eval_v_refl, Env.get, preKeyMsgV] using hPqr⟩ fun _ _ =>
    legWP_letE fun hstDecV hhstDecV => ?_
  have hBaseDV : CkBaseInv hstDecV.1 := by rw [hhstDecV]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ hBaseD
  refine legWP_caseOptV (fun _ => ⟨trivial, hBaseDV⟩) fun _ _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_bindV_triv _ rfl fun _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ => legWP_letE fun noneDec hnoneDec => ?_
  have hNoneDec : RespFit q noneDec.1 ∧ CkFhstInv noneDec.2 := by rw [hnoneDec]; exact ⟨trivial, hBaseDV⟩
  refine legWP_bindV (a := .opt (B authMaxWireLen))
      (R := fun pt? => ∀ pt, pt? = some pt → pt.length ≤ msg0.aeadCt.length)
      (legWP_ite
        (fun _ pt hpt => by
          simp only [eCaseOpt, Expr.eval, eval_v_step, eval_v_refl, Env.get] at hpt
          cases hm : matched? with
          | none => rw [hm] at hpt; simp at hpt
          | some s =>
              rw [hm] at hpt; simp only [eval_iasMsgPlainE, eval_v_refl, widenMsgW_eval, Env.get] at hpt
              split_ifs at hpt; cases Option.some.inj hpt; have hz := (hMatchedOK s hm).1; omega)
        (fun _ => legWP_ite (fun _ _ hpt => nomatch hpt)
          (fun _ => ⟨by simpa only [LegDomShort, Expr.eval, eval_pkmAeadCt, eval_v_step, eval_v_refl, Env.get, preKeyMsgV] using hCt,
            fun _ hdec _ hpt => by
              have h0 := honest_aeadDec hdec hpt
              simpa only [Expr.eval, eval_pkmAeadCt, eval_v_step, eval_v_refl, Env.get, preKeyMsgV] using h0⟩)))
      fun pt? hptLe => legWP_caseOptV (fun _ => hNoneDec) fun pt hpt => ?_
  have hpt0 := hptLe pt (by simpa only [eval_v_step, eval_v_refl, Env.get] using hpt)
  refine legWP_bindV_triv _ rfl fun _ =>
    legWP_letP (a := authRespTy) (Q := RespFit q)
      (respFit_recv_caseOpt q msg0 hq _ _ _ _ _ _ hkem (by simpa only [eval_v_step, eval_v_refl, Env.get] using hdkB)
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hrk1)
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hck11)
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hpt0))
      fun _ hresp => legWP_letas hstDec.1 (by simp only [eval_ahsBase, eval_v_step, eval_v_refl, Env.get]) ?_
  cases opk with
  | true =>
      refine legWP_letP_ite_true CkBaseInv ?_ fun _ hbase' =>
        legWP_ret_pair (by simpa only [eval_v_step, eval_v_refl, Env.get] using hresp)
          (ckFhstInv_ahsfMk_ahsUpd (by simpa only [eval_v_refl, Env.get] using hbase'))
      exact ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [eval_asPrincipals, eval_v_refl, Env.get] using hBaseD.prin_ok)
        (by simpa only [eval_asSpkBundles, eval_v_refl, Env.get] using hBaseD.spk_ok)
        (opkEntries_mark_ok K_on _ _ _ (by simpa only [eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get] using hFhst.opk_ok))
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hroC')
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hrtC')
  | false =>
      refine legWP_letP_ite_false CkBaseInv ?_ fun _ hbase' =>
        legWP_ret_pair (by simpa only [eval_v_step, eval_v_refl, Env.get] using hresp)
          (ckFhstInv_ahsfMk_ahsUpd (by simpa only [eval_v_refl, Env.get] using hbase'))
      exact ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa only [eval_asPrincipals, eval_v_refl, Env.get] using hBaseD.prin_ok)
        (by simpa only [eval_asSpkBundles, eval_v_refl, Env.get] using hBaseD.spk_ok)
        (by simpa only [eval_asOpkEntries, eval_v_refl, Env.get] using hBaseD.opk_ok)
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hroC')
        (by simpa only [eval_v_step, eval_v_refl, Env.get] using hrtC')

private theorem legWP_cpaResumeHC {S : Setup} {n : ℕ}
    {cs0 : cpaStTy.denote} {sh0 : idealShadowTy.denote} {pl0 : cpaPayloadTy.denote}
    {x₂ : (Ty.opt (B authMaxWireLen)).denote} (q : AuthQuery S) (ch : Bytes × Bytes × Bytes)
    (hFhst : CkFhstInv cs0.2.2) (hSh : CpaShadowInv sh0)
    (hPl : CpaPayloadInv q ch pl0) (hHon₂ : CpaIn₂Honest ch x₂) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n) cpaResumeHC
      (.cons (cs0, sh0) (.cons pl0 (.cons x₂ .nil)))
      (fun r => RespFit q r.1 ∧ CkFhstInv r.2.1.2.2 ∧ CpaShadowInv r.2.2) := by
  have hCt : ((getDBytes (.var .zero : Expr pqxdhOps [.opt (B authMaxWireLen)] (.opt (B authMaxWireLen)))).eval
      (.cons x₂ .nil)).length ≤ pl0.2.2.2.2.1.1.length + 24 := by
    cases x₂ with
    | none => change ([] : Bytes).length ≤ _; simp
    | some ct =>
        have h1 := hHon₂ ct rfl; rw [hPl.2.1] at h1
        have hEq := hPl.2.2.1; change ct.length ≤ _; omega
  unfold cpaResumeHC
  refine legWP_letas cs0 rfl <| legWP_letas sh0 rfl <| legWP_letas cs0.1 rfl <| legWP_letas cs0.2.2 rfl ?_
  exact legWP_bindV (a := .prod RSF idealShadowTy)
    (R := fun res => RespFit q res.1.1 ∧ CkFhstInv res.1.2 ∧ CpaShadowInv res.2)
    (legWP_finishCpaHC q ch (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh)
      (by simpa [Expr.eval, Env.get] using hPl)
      (by simpa [getDBytes, eCaseOpt, litB, Expr.eval, Env.get] using hCt) (fun _ h => h))
    fun _ hr => ⟨hr.1, hr.2.1, hr.2.2⟩

private theorem legWP_initPrinKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun u' =>
        initPrin1KeyFixedKB F f u')
      (.cons (fhst, u.val) .nil) (fun rsf => RespFit (.initPrin u) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas u.val rfl ?_
  unfold initPrin1KeyFixedKB initPrin1KeyFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_sample fun _ hs0 => legWP_query .x25519Base trivial fun _ hik => ?_
  have hik32 := (honest_x25519Base hik).le
  refine ⟨⟨hik32, hik32⟩, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e he => ?_) (by simpa [Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [Expr.eval, Env.get] using hF.opk_ok) (by simpa [Expr.eval, Env.get] using hF.ro_ok)
    (by simpa [Expr.eval, Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hs0.le, hik32, hs0.le, hik32⟩; exact hF.prin_ok e hm]

private theorem legWP_corruptKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun u' =>
        corruptFixedKB F f u')
      (.cons (fhst, u.val) .nil) (fun rsf => RespFit (.corruptIK u) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas u.val rfl ?_
  unfold corruptFixedKB corruptFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_caseOptV (fun _ => ⟨trivial, hF⟩) fun e hf => ?_
  have heOK := hF.prin_ok e (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine ⟨⟨heOK.1, heOK.2.2.1⟩, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun e' he' => ?_) (by simpa [Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [Expr.eval, Env.get] using hF.opk_ok) (by simpa [Expr.eval, Env.get] using hF.ro_ok)
    (by simpa [Expr.eval, Env.get] using hF.root_ok))⟩
  simp only [eMap, Expr.eval, eval_asPrincipals, eval_v_step, eval_v_refl, Env.get, List.mem_map] at he'
  obtain ⟨e0, he0, rfl⟩ := he'; have h0 := hF.prin_ok e0 (List.mem_of_mem_take he0); split_ifs <;> exact h0

private theorem legWP_genSpkKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (j : Fin S.N_recv) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun x => genSpkFixedKB F f x)
      (.cons (fhst, (u.val, j.val)) .nil) (fun rsf => RespFit (.genSPK u j) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas (u.val, j.val) rfl ?_
  unfold genSpkFixedKB genSpkFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ => legWP_caseOptV (fun _ => ⟨trivial, hF⟩) fun uE hf => ?_
  have huOK := hF.prin_ok uE (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  refine legWP_sample fun _ hspkSk => legWP_query .x25519Base trivial fun _ hspkPk =>
    legWP_sample fun _ _ => legWP_query (.sigSign 33) trivial fun _ hsig1 =>
    legWP_sample fun _ _ => legWP_query .kemKeyGen trivial fun _ hkp =>
    legWP_sample fun _ _ => legWP_query (.sigSign 1569) trivial fun _ hsig2 => ?_
  have hp1 := (honest_x25519Base hspkPk).le; have hs1 := (honest_sigSign hsig1).le
  have hkp' := honest_kemKeyGen hkp; have hs2 := (honest_sigSign hsig2).le
  refine ⟨⟨huOK.2.1, hp1, hs1, fun _ hp => by simp [Expr.eval] at hp, hkp'.1.le, hs2⟩,
    ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa [Expr.eval, Env.get] using hF.prin_ok) (fun e he => ?_)
      (by simpa [Expr.eval, Env.get] using hF.opk_ok) (by simpa [Expr.eval, Env.get] using hF.ro_ok)
      (by simpa [Expr.eval, Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asSpkBundles, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;>
    [exact ⟨hspkSk.le, hp1, hs1, hkp'.2.le, hkp'.1.le, hs2⟩; exact hF.spk_ok e hm]

private theorem legWP_genOpkKB {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun x => genOpkFixedKB F f x)
      (.cons (fhst, (u.val, (j.val, o.val))) .nil)
      (fun rsf => RespFit (.genOPK u j o) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas (u.val, (j.val, o.val)) rfl ?_
  unfold genOpkFixedKB genOpkFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_sample fun _ hsk => legWP_query .x25519Base trivial fun _ hpk => ?_
  have hpk32 := (honest_x25519Base hpk).le
  refine ⟨hpk32, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Expr.eval, Env.get] using hF.prin_ok) (by simpa [Expr.eval, Env.get] using hF.spk_ok)
    (fun e he => ?_) (by simpa [Expr.eval, Env.get] using hF.ro_ok)
    (by simpa [Expr.eval, Env.get] using hF.root_ok))⟩
  simp only [Expr.eval, eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get] at he
  rcases List.mem_cons.mp he with rfl | hm <;> [exact ⟨hsk.le, hpk32⟩; exact hF.opk_ok e hm]

private theorem legWP_registerKB {S : Setup} {n : ℕ}
    (sk : Bytes) (fhst : authHybridStateFixedTy.denote) (hF : CkFhstInv fhst) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun f => letV (.snd (.var (.succ .zero))) fun sk' => registerFixedKB f sk')
      (.cons (fhst, sk) .nil) (fun rsf => RespFit (S := S) (.registerKey sk) rsf.1 ∧ CkFhstInv rsf.2) := by
  refine legWP_letas fhst rfl <| legWP_letas sk rfl ?_
  unfold registerFixedKB registerFixedB
  refine legWP_letas fhst.1.1 (by simp) <| legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_ite (fun _ => ⟨trivial, hF⟩) fun _ =>
    legWP_query .x25519Base trivial fun _ hpk => legWP_query .pow8 trivial fun _ _ =>
      ⟨(honest_x25519Base hpk).le, ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by simpa [Expr.eval, Env.get] using hF.prin_ok) (by simpa [Expr.eval, Env.get] using hF.spk_ok)
        (by simpa [Expr.eval, Env.get] using hF.opk_ok) (by simpa [Expr.eval, Env.get] using hF.ro_ok)
        (by simpa [Expr.eval, Env.get] using hF.root_ok))⟩

end HonestStateAndLegWP

/-! ## 2. Atomic `GsuppOK` Combinators & Full `cpaKind{Init,HandlePre,Resume,HandlePost}` Proofs -/

section HonestGsuppAndTop

private def GsuppOK {ι : Type} {T : _root_.OracleSpec ι} (I : Iface pqAtomicSig T) (A : AnsPred I)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ)
    (P : t.denote → Prop) : Prop := ∀ y ∈ gsupp I A (wireEval c ρ), P y

private theorem GsuppOK.run {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : GsuppOK I A c ρ P) {y : t.denote} (hy : y ∈ gsupp I A (wireEval c ρ)) : P y := h y hy

private theorem GsuppOK.ret {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (h : P (e.eval ρ)) : GsuppOK I A (.ret e) ρ P := fun _ hy => (mem_gsupp_pure hy).symm ▸ h

private theorem GsuppOK.bind {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) b}
    {ρ : Env Γ} {R : a.denote → Prop} {P : b.denote → Prop}
    (hc : GsuppOK I A c ρ R) (hk : ∀ x, R x → GsuppOK I A k (.cons x ρ) P) :
    GsuppOK I A (.bind c k) ρ P := fun y hy => let ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; hk x (hc x hx) y hyk

private theorem GsuppOK.letC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {k : Comp pqAtomicOps I (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hk : GsuppOK I A k (.cons (e.eval ρ) ρ) P) : GsuppOK I A (.bind (.ret e) k) ρ P :=
  GsuppOK.bind (GsuppOK.ret rfl) (fun _ hx => hx.symm ▸ hk)

private theorem GsuppOK.ite {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {b : Expr pqAtomicOps Γ .bool} {c d : Comp pqAtomicOps I Γ t} {ρ : Env Γ} {P : t.denote → Prop}
    (ht : b.eval ρ = true → GsuppOK I A c ρ P) (hf : b.eval ρ = false → GsuppOK I A d ρ P) :
    GsuppOK I A (.ite b c d) ρ P := fun y hy => by
  cases hb : b.eval ρ <;>
    [exact hf hb y (by simpa only [wireEval, hb, Bool.false_eq_true, ↓reduceIte] using hy);
     exact ht hb y (by simpa only [wireEval, hb, ↓reduceIte] using hy)]

private theorem GsuppOK.caseSum {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {a b c : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.sum a b)} {kl : Comp pqAtomicOps I (a :: Γ) c}
    {kr : Comp pqAtomicOps I (b :: Γ) c} {ρ : Env Γ} {P : c.denote → Prop}
    (hl : ∀ x, e.eval ρ = .inl x → GsuppOK I A kl (.cons x ρ) P)
    (hr : ∀ x, e.eval ρ = .inr x → GsuppOK I A kr (.cons x ρ) P) :
    GsuppOK I A (.caseSum e kl kr) ρ P := fun y hy => by
  cases he : e.eval ρ with
  | inl x => exact hl x he y (by simpa only [wireEval, he] using hy)
  | inr x => exact hr x he y (by simpa only [wireEval, he] using hy)

private theorem GsuppOK.shArmC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R : (Ty.prod r σR).denote → Prop} {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (harm : GsuppOK I A arm (.cons xv (.cons p.1 ρ)) R)
    (hP : ∀ out, R out → P (out.1, (out.2, p.2))) :
    GsuppOK I A (shadowArmC (sh := sh) arm) (.cons xv (.cons p ρ)) P :=
  gsupp_shadowArmC (P := fun x y z => P (x, (y, z))) A (fun out hout => hP out (harm out hout))

private theorem GsuppOK.shBindC {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R₀ : (Ty.prod t sh).denote → Prop} {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (hpre : GsuppOK I A pre (.cons xv (.cons p.1 (.cons p.2 ρ))) R₀)
    (hpost : ∀ out, R₀ out → GsuppOK I A post (.cons out.1 (.cons xv (.cons p.1 ρ)))
      (fun res => P (res.1, (res.2, out.2)))) :
    GsuppOK I A (shadowBindC pre post) (.cons xv (.cons p ρ)) P := by
  intro y hy; unfold shadowBindC at hy
  obtain ⟨u1, hu1, hy1⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hu1
  obtain ⟨u2, hu2, hy2⟩ := mem_gsupp_bind hy1; cases mem_gsupp_pure hu2
  obtain ⟨out, hout, hy3⟩ := mem_gsupp_bind hy2
  rw [wireEval_rename pre shPreRen (.cons xv (.cons p.1 (.cons p.2 ρ))) _
    (fun {_} wv => by cases wv with | zero => rfl | succ w1 => cases w1 with | zero => rfl | succ w2 => cases w2 <;> rfl)] at hout
  obtain ⟨res, hres, hy4⟩ := mem_gsupp_bind hy3
  obtain ⟨u3, hu3, hres'⟩ := mem_gsupp_bind hres; cases mem_gsupp_pure hu3
  rw [wireEval_rename post shPostRen (.cons out.1 (.cons xv (.cons p.1 ρ))) _
    (fun {_} wv => by cases wv with | zero => rfl | succ w1 => cases w1 with | zero => rfl | succ w2 => cases w2 <;> rfl)] at hres'
  cases mem_gsupp_pure hy4; exact hpost out (hpre out hout) res hres'

private theorem GsuppOK.shBind2C {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {a σR sh t r₁ r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    {xv : a.denote} {p : (Ty.prod σR sh).denote} {ρ : Env Γ}
    {R₀ : (Ty.prod t sh).denote → Prop} {R₁ : (Ty.prod t sh).denote → r₁.denote → Prop}
    {P : (Ty.prod r (Ty.prod σR sh)).denote → Prop}
    (hpre : GsuppOK I A pre (.cons xv (.cons p.1 (.cons p.2 ρ))) R₀)
    (hpost1 : ∀ out, R₀ out → GsuppOK I A post1 (.cons out.1 (.cons xv (.cons p.1 ρ))) (R₁ out))
    (hpost2 : ∀ out, R₀ out → ∀ rv, R₁ out rv →
      GsuppOK I A post2 (.cons rv (.cons xv (.cons p.1 ρ))) (fun res => P (res.1, (res.2, out.2)))) :
    GsuppOK I A (shadowBind2C pre post1 post2) (.cons xv (.cons p ρ)) P :=
  gsupp_shadowBind2C (P := fun x y z => P (x, (y, z))) A (fun out hout rv hrv res hres =>
    hpost2 out (hpre out hout) rv (hpost1 out (hpre out hout) rv hrv) res hres)

private theorem GsuppOK.liftPrim1 {n : ℕ} {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) {P : r.denote → Prop}
    (h : LegWP (pullAns HonestPrimAns) (LegDomShort n n n) c (.cons (projVal a (e.eval ρ)) .nil) P) :
    GsuppOK pqAuthPrimIface HonestPrimAns (liftAuthPrim1 c e) ρ (fun y => P (projVal r y)) := by
  have hs := (legWP_sound HonestPrimAns n n n c (.cons (projVal a (e.eval ρ)) .nil) h).2
  have hEnv : embedEnv (.cons (projVal a (e.eval ρ)) .nil) = .cons (e.eval ρ) .nil := by
    simp only [embedEnv, embedVal_projVal]
  rw [hEnv] at hs; exact fun y hy => hs y (mem_gsupp_liftAuthPrim1 HonestPrimAns c e ρ hy)

private theorem GsuppOK.skipShadow {ι : Type} {T : _root_.OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {σR σH t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I (σR :: Γ) t} {s : σR.denote} {sh : σH.denote} {ρ : Env Γ} {P : t.denote → Prop}
    (hc : GsuppOK I A c (.cons s ρ) P) :
    GsuppOK I A (compRename skipShadowRen c) (.cons s (.cons sh ρ)) P := fun y hy => by
  rw [wireEval_rename c skipShadowRen (.cons s ρ) _ (fun {_} wv => by cases wv <;> rfl)] at hy
  exact hc y hy

private theorem GsuppOK.mapPrim {n : ℕ} {Γ : List (Ty pqSig)} {r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ r) (ρ : Env Γ) {ρ' : Env (embedCtx Γ)} (hEnv : embedEnv ρ = ρ')
    {P : r.denote → Prop} (h : LegWP (pullAns HonestPrimAns) (LegDomShort n n n) c ρ P) :
    GsuppOK pqAuthPrimIface HonestPrimAns (mapComp tlAuthPrim c) ρ' (fun y => P (projVal r y)) := by
  have hs := (legWP_sound HonestPrimAns n n n c ρ h).2; rwa [hEnv] at hs

private theorem eval_liftExpr1 {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ = embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  dsimp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) _ (.cons (argE.eval ρ) .nil) _
    (fun {_} wv => match wv with | .zero => rfl | .succ w => nomatch w),
    ← show embedEnv (.cons (projVal a (argE.eval ρ)) .nil) = .cons (argE.eval ρ) .nil from
      congrArg (Env.cons · .nil) (embedVal_projVal a (argE.eval ρ)), mapExpr_eval]

private theorem eval_liftExpr2 {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c) (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  dsimp only [liftExpr2, Expr.eval]
  rw [exprRename_eval arg0 Var.succ ρ _ (fun {_} _ => rfl),
    exprRename_eval (mapExpr e) _ (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil)) _
      (fun {_} wv => match wv with | .zero => rfl | .succ .zero => rfl | .succ (.succ w) => nomatch w),
    ← show embedEnv (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil)) =
        .cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil) from
      congrArg₂ Env.cons (embedVal_projVal a _) (congrArg (Env.cons · .nil) (embedVal_projVal b _)),
    mapExpr_eval]

private theorem embedVal_roList (l : (Ty.list (.prod (B 192) drKeyTy)).denote) :
    embedVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_roList (l : (embedTy (.list (.prod (B 192) drKeyTy))).denote) :
    projVal (.list (.prod (B 192) drKeyTy)) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem embedVal_rtList (l : (Ty.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))).denote) :
    embedVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih
private theorem projVal_rtList (l : (embedTy (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))))).denote) :
    projVal (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32)))) l = l := by
  induction l with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih

private theorem eval_fixedRoCacheE {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy)) (ρ : Env Γ) :
    (fixedRoCacheE fhstE).eval ρ = roListV (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  unfold fixedRoCacheE; rw [eval_liftExpr1]; exact embedVal_roList _
private theorem eval_fixedRootRoCacheE {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy)) (ρ : Env Γ) :
    (fixedRootRoCacheE fhstE).eval ρ = rootListV (projVal authHybridStateFixedTy (fhstE.eval ρ)).1.1 := by
  unfold fixedRootRoCacheE; rw [eval_liftExpr1]; exact embedVal_rtList _

private theorem ckFhstInv_fixedSetRo {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy))
    (roE : Expr pqAtomicOps Γ (embedTy (.list (.prod (B 192) drKeyTy)))) (ρ : Env Γ)
    (hF : CkFhstInv (projVal authHybridStateFixedTy (fhstE.eval ρ)))
    (hRo : ∀ kv ∈ roE.eval ρ, DrKeyBytes32 kv.2) :
    CkFhstInv (projVal authHybridStateFixedTy ((fixedSetRoCacheE fhstE roE).eval ρ)) := by
  unfold fixedSetRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal, projVal_roList]
  exact ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Expr.eval, Env.get] using hF.prin_ok) (by simpa [Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [Expr.eval, Env.get] using hF.opk_ok) (by simpa [Expr.eval, Env.get] using hRo)
    (by simpa [Expr.eval, Env.get] using hF.root_ok))

private theorem ckFhstInv_fixedSetRootRo {Γ : List (Ty pqAtomicSig)}
    (fhstE : Expr pqAtomicOps Γ (embedTy authHybridStateFixedTy))
    (rtE : Expr pqAtomicOps Γ (embedTy (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))))))
    (ρ : Env Γ) (hF : CkFhstInv (projVal authHybridStateFixedTy (fhstE.eval ρ)))
    (hRt : ∀ kv ∈ rtE.eval ρ, Pair32Bytes32 kv.2) :
    CkFhstInv (projVal authHybridStateFixedTy ((fixedSetRootRoCacheE fhstE rtE).eval ρ)) := by
  unfold fixedSetRootRoCacheE; dsimp only; rw [eval_liftExpr2, projVal_embedVal, projVal_rtList]
  exact ckFhstInv_fhstSetBase _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by simpa [Expr.eval, Env.get] using hF.prin_ok) (by simpa [Expr.eval, Env.get] using hF.spk_ok)
    (by simpa [Expr.eval, Env.get] using hF.opk_ok) (by simpa [Expr.eval, Env.get] using hF.ro_ok)
    (by simpa [Expr.eval, Env.get] using hRt))

private theorem GsuppOK.syncRoBoth (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2)
    (hRt : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2) :
    GsuppOK pqAuthPrimIface HonestPrimAns (syncRoBothC cap roListE rootListE roBothE) ρ
      (fun both' => ∃ L m hBnd, RoBothAvlInv L m hBnd both') :=
  fun _ hboth' => syncRoBothC_preserves_ex _ _ _ ρ hAvl hRo hRt hboth'

private theorem GsuppOK.roStep (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ)
    {rtT : roRootAvlTy.denote} (rtTbl : RoRootAvlInv L m hBnd rtT)
    (ht : RoAvlInv L m hBnd (tblE.eval ρ)) (hSec : (secE.eval ρ).length ≤ L) :
    GsuppOK aiAuthPrim.toIface HonestPrimAns (roShadowStepC aiAuthPrim cap roListE tblE secE) ρ
      (fun out => DrKeyBytes32 out.1 ∧ (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' (out.2.2, rtT)) ∧
        ∀ kv ∈ out.2.1, kv ∈ roListE.eval ρ ∨ (kv.1 = secE.eval ρ ∧ DrKeyBytes32 kv.2)) :=
  fun _ hout =>
    let ⟨h1, h2, h3⟩ := roShadowStepC_preserves aiAuthPrim HonestPrimAns cap roListE tblE secE ρ rfl ht hSec hout
    ⟨h1, ⟨L, m + 1, _, h2, rtTbl.mono le_rfl (Nat.le_succ m) (by omega)⟩, h3⟩

private theorem GsuppOK.roRootStep (cap : ℕ) {L m hBnd : ℕ} {Γ : List (Ty pqAtomicSig)}
    (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy) (tblE : Expr pqAtomicOps Γ roRootAvlTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    {roT : roAvlTy.denote} (roTbl : RoAvlInv L m hBnd roT)
    (ht : RoRootAvlInv L m hBnd (tblE.eval ρ))
    (hInp : (inpE.eval ρ).1.length ≤ L ∧ (inpE.eval ρ).2.length ≤ L) :
    GsuppOK aiAuthPrim.toIface HonestPrimAns
      (roRootShadowStepC aiAuthPrim cap rootListE tblE inpE) ρ
      (fun out => Pair32Bytes32 out.1 ∧ (∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' (roT, out.2.2)) ∧
        ∀ kv ∈ out.2.1, kv ∈ rootListE.eval ρ ∨ (kv.1 = inpE.eval ρ ∧ Pair32Bytes32 kv.2)) :=
  fun _ hout =>
    let ⟨h1, h2, h3⟩ := roRootShadowStepC_preserves aiAuthPrim HonestPrimAns cap rootListE tblE inpE ρ rfl ht hInp hout
    ⟨h1, ⟨L, m + 1, _, roTbl.mono le_rfl (Nat.le_succ m) (by omega), h2⟩, h3⟩

private noncomputable def dispEvalAux {S : Setup} {σ out : Ty pqAtomicSig}
    (q : (authCodec S).Q.denote) (ρ : Env [σ, (authCodec S).Q])
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [σ, (authCodec S).Q]) out)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [σ, (authCodec S).Q]) out)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [σ, (authCodec S).Q]) out)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [σ, (authCodec S).Q]) out)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [σ, (authCodec S).Q]) out)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [σ, (authCodec S).Q]) out)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [σ, (authCodec S).Q]) out)
    (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [σ, (authCodec S).Q]) out) :
    OracleComp (unifSpec + wireSpec pqAuthPrimIface) out.denote :=
  match q with
  | .inl x => wireEval a0 (.cons x ρ)
  | .inr (.inl x) => wireEval a1 (.cons x ρ)
  | .inr (.inr (.inl x)) => wireEval a2 (.cons x ρ)
  | .inr (.inr (.inr (.inl x))) => wireEval a3 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval a4 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval a5 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval a6 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval a7 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => wireEval a8 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval a9 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => wireEval a10 (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => wireEval a11 (.cons x ρ)

private theorem wireEval_dispAux {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (q : (authCodec S).Q.denote) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    wireEval (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
      a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons q .nil)) =
    dispEvalAux q (.cons s (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  dsimp only [dispatchAuthQ, dispEvalAux, wireEval, Expr.eval, Env.get]
  rcases q with x | x | x | x | x | x | x | x | x | x | x | x
  · rfl
  all_goals
    dsimp only [wireEval, Expr.eval, Env.get, Expr.v0]
    exact wireEval_rename _ _ (.cons x (.cons s (.cons _ .nil))) _ (fun {_} wv => by cases wv <;> rfl)

private theorem dispEvalAux_qenc {S : Setup} {σ out : Ty pqAtomicSig}
    (t : AuthQuery S) (ρ : Env [σ, (authCodec S).Q]) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    dispEvalAux (out := out) ((authCodec S).qenc t) ρ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 =
    match t with
    | .initPrin u => wireEval a0 (.cons u.val ρ)
    | .corruptIK u => wireEval a1 (.cons u.val ρ)
    | .genSPK u j => wireEval a2 (.cons (u.val, j.val) ρ)
    | .genOPK u j o => wireEval a3 (.cons (u.val, (j.val, o.val)) ρ)
    | .sendOPK u i bu m0 m1 => wireEval a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
    | .sendNoOPK u i bu m0 m1 => wireEval a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) ρ)
    | .recvOPK u j o msg => wireEval a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) ρ)
    | .recvNoOPK u j l msg => wireEval a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) ρ)
    | .roQuery sec => wireEval a8 (.cons sec ρ)
    | .roRootQuery rk dh => wireEval a9 (.cons (rk, dh) ρ)
    | .revealDhSecrets => wireEval a10 (.cons () ρ)
    | .registerKey sk => wireEval a11 (.cons sk ρ) := by
  rw [authQenc_eq t]; cases t <;> rfl

private theorem GsuppOK.dispAuthQ {S : Setup} {σ out : Ty pqAtomicSig}
    (s : σ.denote) (t : AuthQuery S) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) {P : out.denote → Prop}
    (h0 : ∀ u, t = .initPrin u → GsuppOK pqAuthPrimIface HonestPrimAns a0 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h1 : ∀ u, t = .corruptIK u → GsuppOK pqAuthPrimIface HonestPrimAns a1 (.cons u.val (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h2 : ∀ u j, t = .genSPK u j → GsuppOK pqAuthPrimIface HonestPrimAns a2 (.cons (u.val, j.val) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h3 : ∀ u j o, t = .genOPK u j o → GsuppOK pqAuthPrimIface HonestPrimAns a3 (.cons (u.val, (j.val, o.val)) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h4 : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 →
      GsuppOK pqAuthPrimIface HonestPrimAns a4 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h5 : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 →
      GsuppOK pqAuthPrimIface HonestPrimAns a5 (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h6 : ∀ u j o msg, t = .recvOPK u j o msg →
      GsuppOK pqAuthPrimIface HonestPrimAns a6 (.cons (embedVal recvQTy (u.val, (j.val, (o.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h7 : ∀ u j l msg, t = .recvNoOPK u j l msg →
      GsuppOK pqAuthPrimIface HonestPrimAns a7 (.cons (embedVal recvQTy (u.val, (j.val, (l.val, preKeyMsgV msg)))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h8 : ∀ sec, t = .roQuery sec → GsuppOK pqAuthPrimIface HonestPrimAns a8 (.cons sec (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h9 : ∀ rk dh, t = .roRootQuery rk dh → GsuppOK pqAuthPrimIface HonestPrimAns a9 (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h10 : t = .revealDhSecrets → GsuppOK pqAuthPrimIface HonestPrimAns a10 (.cons () (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h11 : ∀ sk, t = .registerKey sk → GsuppOK pqAuthPrimIface HonestPrimAns a11 (.cons sk (.cons s (.cons ((authCodec S).qenc t) .nil))) P) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
        a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) (.cons s (.cons ((authCodec S).qenc t) .nil)) P := by
  intro y hy; rw [wireEval_dispAux, dispEvalAux_qenc] at hy; cases t with
  | initPrin u => exact h0 u rfl y hy
  | corruptIK u => exact h1 u rfl y hy
  | genSPK u j => exact h2 u j rfl y hy
  | genOPK u j o => exact h3 u j o rfl y hy
  | sendOPK u i bu m0 m1 => exact h4 u i bu m0 m1 rfl y hy
  | sendNoOPK u i bu m0 m1 => exact h5 u i bu m0 m1 rfl y hy
  | recvOPK u j o msg => exact h6 u j o msg rfl y hy
  | recvNoOPK u j l msg => exact h7 u j l msg rfl y hy
  | roQuery sec => exact h8 sec rfl y hy
  | roRootQuery rk dh => exact h9 rk dh rfl y hy
  | revealDhSecrets => exact h10 rfl y hy
  | registerKey sk => exact h11 sk rfl y hy

attribute [local irreducible] GsuppOK

private theorem GsuppOK.syncFixed (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsfE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authFixedAtomicTy))
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListV (projVal authHybridStateFixedTy (rsfE.eval ρ).2).1.1, DrKeyBytes32 kv.2)
    (hRt : ∀ kv ∈ rootListV (projVal authHybridStateFixedTy (rsfE.eval ρ).2).1.1, Pair32Bytes32 kv.2) :
    GsuppOK pqAuthPrimIface HonestPrimAns (syncFixedShadowRespC cap rsfE roBothE) ρ
      (fun rv => rv.1 = (rsfE.eval ρ).1 ∧ rv.2.1 = (rsfE.eval ρ).2 ∧
        ∃ L m hBnd, RoBothAvlInv L m hBnd rv.2.2) := by
  unfold syncFixedShadowRespC; apply GsuppOK.letC
  refine GsuppOK.bind (GsuppOK.syncRoBoth cap _ _ _ _ hAvl ?_ ?_) (fun _ hboth' => GsuppOK.ret ⟨rfl, rfl, hboth'⟩)
  · erw [eval_fixedRoCacheE]; exact hRo
  · erw [eval_fixedRootRoCacheE]; exact hRt

private theorem cpaHonestSt_cpaRebuildE {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy cpaStTy)) (fsE : Expr pqAtomicOps Γ authFixedShadowStTy)
    (ρ : Env Γ) (sh : shA.denote) (hFhst : CkFhstInv (projVal authHybridStateFixedTy (fsE.eval ρ).1))
    (hSh : CpaShadowInv (projVal idealShadowTy sh))
    (hAvl : ∃ L m hBnd, RoBothAvlInv L m hBnd (fsE.eval ρ).2) :
    CpaHonestSt ((cpaRebuildE sE fsE).eval ρ, sh) := ⟨hFhst, hSh, hAvl⟩

private theorem cpaBaseArm_honest {S : Setup} {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    {n : ℕ} (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (xv : (embedTy arg).denote) (s : CpaSt.denote) (ρ : Env Γ)
    (hSt : CpaHonestSt s)
    (hWP : LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.var .zero)) fun fhst => letV (.snd (.var (.succ .zero))) fun x => step fhst x)
      (.cons (projVal authHybridStateFixedTy s.1.1.2.2, projVal arg xv) .nil)
      (fun rsf => RespFit t rsf.1 ∧ CkFhstInv rsf.2)) :
    GsuppOK pqAuthPrimIface HonestPrimAns (shadowArmC (sh := shA) (cpaBaseArmC S step))
      (.cons xv (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CpaHonestSt vr.2) := by
  refine GsuppOK.shArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec t out.1)).length ≤ n ∧ CpaHonestSt (out.2, s.2))
    ?_ (fun _ h => h)
  unfold cpaBaseArmC
  refine GsuppOK.bind (GsuppOK.liftPrim1 (n := n) (r := RSF)
      (P := fun rsf => RespFit t rsf.1 ∧ CkFhstInv rsf.2) _ _ _ hWP)
    fun rsf hrsf => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht rsf.1 hrsf.1,
      cpaHonestSt_cpaRebuildE (.fst .v2) (.pair (.snd .v0) (.snd .v2)) _ s.2 hrsf.2 hSt.2.1 hSt.2.2⟩

private theorem cpaRecvArm_honest {S : Setup} {F : AuthKindFuels} {opk : Bool} {n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (xv : authRecvQAtomicTy.denote) (s : CpaSt.denote) (ρ : Env Γ)
    (hSt : CpaHonestSt s)
    (hWP : LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.fst (.var .zero))) fun fhst => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh =>
       bindV (cpaRecvKC S F.K_on F.K_ro opk fhst x sh) fun r => .ret (.pair (v r) (v sh)))
      (.cons ((projVal authHybridStateFixedTy s.1.1.2.2, projVal recvQTy xv), projVal idealShadowTy s.2) .nil)
      (fun rs => RespFit t rs.1.1 ∧ CkFhstInv rs.1.2 ∧ CpaShadowInv rs.2)) :
    GsuppOK pqAuthPrimIface HonestPrimAns (cpaRecvArmC S F opk) (.cons xv (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CpaHonestSt vr.2) := by
  unfold cpaRecvArmC
  refine GsuppOK.shBind2C
    (R₁ := fun (out : (Ty.prod (embedTy RSF) shA).denote)
        (rv : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      rv.1 = out.1.1 ∧ rv.2.1 = out.1.2 ∧ ∃ L m hBnd, RoBothAvlInv L m hBnd rv.2.2)
    (GsuppOK.liftPrim1 (n := n) (r := .prod RSF idealShadowTy)
      (P := fun rs => RespFit t rs.1.1 ∧ CkFhstInv rs.1.2 ∧ CpaShadowInv rs.2) _ _ _ hWP)
    (fun out hout => GsuppOK.syncFixed _ _ _ _ hSt.2.2 hout.2.1.ro_ok hout.2.1.root_ok)
    (fun out hout rv ⟨hrv1, hrv2, hAvl'⟩ =>
      GsuppOK.ret ⟨hrv1.symm ▸ encode_rdec_le_of_respFit hn t ht out.1.1 hout.1,
        cpaHonestSt_cpaRebuildE (.fst .v2) (.snd .v0) _ out.2 (hrv2.symm ▸ hout.2.1) hout.2.2 hAvl'⟩)

private theorem cpaRoArm_honest {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (sec : Bytes) (ht : ((authGame S).encQ (.roQuery sec)).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (s : CpaSt.denote) (ρ : Env Γ) (hSt : CpaHonestSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (shadowArmC (sh := shA) (.bind
        (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))))
      (.cons sec (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) vr.1)).length ≤ n ∧ CpaHonestSt vr.2) := by
  refine GsuppOK.shArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roQuery sec) out.1)).length ≤ n ∧ CpaHonestSt (out.2, s.2))
    ?_ (fun _ h => h)
  refine GsuppOK.bind (R := fun (r0 : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      (BitCodec.encode ((authCodec S).rdec (.roQuery sec) r0.1)).length ≤ n ∧
      CkFhstInv (projVal authHybridStateFixedTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) ?_
    (fun r0 hr0 => GsuppOK.ret ⟨hr0.1, cpaHonestSt_cpaRebuildE (.fst .v2) (.snd .v0) _ s.2 hr0.2.1 hSt.2.1 hr0.2.2⟩)
  unfold roFixedShadowArmC; apply GsuppOK.letC
  refine GsuppOK.ite (fun _ => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ trivial, hSt.1, hSt.2.2⟩)
    (fun _ => ?_)
  obtain ⟨L, m, hBnd, hAvl⟩ := hSt.2.2
  refine GsuppOK.bind (GsuppOK.roStep F.K_cap (fixedRoCacheE (.fst (.fst .v0))) (.fst (.snd (.fst .v0))) (.snd .v0) _
    (hAvl.2.mono (Nat.le_max_left L sec.length) le_rfl le_rfl)
    (hAvl.1.mono (Nat.le_max_left L sec.length) le_rfl le_rfl) (Nat.le_max_right L sec.length))
    (fun stepOut ⟨hdk, hAvl', hList⟩ => ?_)
  have hRo' : ∀ kv ∈ stepOut.2.1, DrKeyBytes32 kv.2 := fun kv hkv => by
    rcases hList kv hkv with hmem | ⟨_, hd⟩ <;> [exact hSt.1.ro_ok kv (by rwa [eval_fixedRoCacheE] at hmem); exact hd]
  refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roQuery sec) ht _ ?_, ckFhstInv_fixedSetRo _ _ _ hSt.1 hRo', hAvl'⟩
  unfold aDrKeyAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hdk

private theorem cpaRoRootArm_honest {S : Setup} {F : AuthKindFuels} {n : ℕ} (hn : authWireMin ≤ n)
    (rk dh : Bytes) (ht : ((authGame S).encQ (.roRootQuery rk dh)).length ≤ n)
    {Γ : List (Ty pqAtomicSig)} (s : CpaSt.denote) (ρ : Env Γ) (hSt : CpaHonestSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (shadowArmC (sh := shA) (.bind
        (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
        (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0))))))
      (.cons (rk, dh) (.cons s ρ))
      (fun vr => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) vr.1)).length ≤ n ∧ CpaHonestSt vr.2) := by
  refine GsuppOK.shArmC
    (R := fun out => (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) out.1)).length ≤ n ∧ CpaHonestSt (out.2, s.2))
    ?_ (fun _ h => h)
  refine GsuppOK.bind (R := fun (r0 : (Ty.prod authRespAtomicTy authFixedShadowStTy).denote) =>
      (BitCodec.encode ((authCodec S).rdec (.roRootQuery rk dh) r0.1)).length ≤ n ∧
      CkFhstInv (projVal authHybridStateFixedTy r0.2.1) ∧ (∃ L m hBnd, RoBothAvlInv L m hBnd r0.2.2)) ?_
    (fun r0 hr0 => GsuppOK.ret ⟨hr0.1, cpaHonestSt_cpaRebuildE (.fst .v2) (.snd .v0) _ s.2 hr0.2.1 hSt.2.1 hr0.2.2⟩)
  unfold roRootFixedShadowArmC; apply GsuppOK.letC
  refine GsuppOK.ite (fun _ => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ trivial, hSt.1, hSt.2.2⟩)
    (fun _ => ?_)
  obtain ⟨L, m, hBnd, hAvl⟩ := hSt.2.2
  refine GsuppOK.bind (GsuppOK.roRootStep F.K_cap (fixedRootRoCacheE (.fst (.fst .v0))) (.snd (.snd (.fst .v0))) (.snd .v0) _
    (hAvl.1.mono (Nat.le_max_left L (max rk.length dh.length)) le_rfl le_rfl)
    (hAvl.2.mono (Nat.le_max_left L (max rk.length dh.length)) le_rfl le_rfl)
    ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _), Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩)
    (fun stepOut ⟨hkp, hAvl', hList⟩ => ?_)
  have hRt' : ∀ kv ∈ stepOut.2.1, Pair32Bytes32 kv.2 := fun kv hkv => by
    rcases hList kv hkv with hmem | ⟨_, hd⟩ <;> [exact hSt.1.root_ok kv (by rwa [eval_fixedRootRoCacheE] at hmem); exact hd]
  refine GsuppOK.ret ⟨encode_rdec_le_of_respFit hn (.roRootQuery rk dh) ht _ ?_, ckFhstInv_fixedSetRootRo _ _ _ hSt.1 hRt', hAvl'⟩
  unfold aRootKdfAtomicE; dsimp only [Expr.eval]; rw [eval_liftExpr1, projVal_embedVal]; exact hkp

private abbrev CpaPreOutTy (S : Setup) : Ty pqAtomicSig :=
  .sum (.prod (authCodec S).R CpaSt)
    (.prod (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (.prod (embedTy cpaPayloadTy) CpaSt))

private theorem legWP_peel6 {D E F B C r : Ty pqSig} {n : ℕ}
    {s0 : (D.prod (E.prod F)).denote} {x0 : B.denote} {sh0 : C.denote}
    {body : Var [D.prod (E.prod F), ((D.prod (E.prod F)).prod B).prod C] (D.prod (E.prod F)) →
            Var [B, D.prod (E.prod F), ((D.prod (E.prod F)).prod B).prod C] B →
            Var [C, B, D.prod (E.prod F), ((D.prod (E.prod F)).prod B).prod C] C →
            Var [D, C, B, D.prod (E.prod F), ((D.prod (E.prod F)).prod B).prod C] D →
            Var [E, D, C, B, D.prod (E.prod F), ((D.prod (E.prod F)).prod B).prod C] E →
            Var [F, E, D, C, B, D.prod (E.prod F), ((D.prod (E.prod F)).prod B).prod C] F →
            Comp pqxdhOps pqPrimIface [F, E, D, C, B, D.prod (E.prod F), ((D.prod (E.prod F)).prod B).prod C] r}
    {P : r.denote → Prop}
    (h : LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (letV (.fst (.fst (.var .zero))) fun s => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
       letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v s)) fun idx =>
       letV (.fst (.snd (v s))) fun ns => letV (.snd (.snd (v s))) fun fhst => body s x sh idx ns fhst)
      (.cons ((s0, x0), sh0) .nil) P) :
    LegWP (pullAns HonestPrimAns) (LegDomShort n n n)
      (body .zero .zero .zero .zero .zero .zero)
      (.cons s0.2.2 (.cons s0.2.1 (.cons s0.1 (.cons sh0 (.cons x0 (.cons s0 (.cons ((s0, x0), sh0) .nil))))))) P := h

private theorem cpaSendPreArm_honest {S : Setup} {F : AuthKindFuels} {opk : Bool} {n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (xv : authSendQAtomicTy.denote) (s : CpaSt.denote) (hSt : CpaHonestSt s)
    (hq : (∃ u i bu, t = .sendOPK u i bu (projVal sendQTy xv).2.2.2.1 (projVal sendQTy xv).2.2.2.2) ∨
      (∃ u i bu, t = .sendNoOPK u i bu (projVal sendQTy xv).2.2.2.1 (projVal sendQTy xv).2.2.2.2))
    (hm0_9 : 9 * (projVal sendQTy xv).2.2.2.1.length ≤ n)
    (hm1_9 : 9 * (projVal sendQTy xv).2.2.2.2.length ≤ n) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (.bind (.ret (.fst .v1)) (.bind (.ret (.snd .v2))
        (.bind (liftAuthPrim1
            (letV (.fst (.fst (.var .zero))) fun cs => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
             letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v cs)) fun idx =>
             letV (.fst (.snd (v cs))) fun ns => letV (.snd (.snd (v cs))) fun fhst =>
             bindV (cpaSendSlotKB S F.K_on F.K_ro opk true idx ns fhst x sh) fun rs =>
             letV (.fst (v rs)) fun r =>
             caseSumV (v r)
               (fun d => .ret (.pair (.inl (.pair (.fst (v d)) (.pair (v idx) (.snd (v d))))) (.snd (v rs))))
               (fun p => .ret (.pair (.inr (.pair (.fst (v p))
                 (.pair (.fst (.snd (v p))) (.pair (v idx) (.snd (.snd (v p))))))) (.snd (v rs)))))
            (.pair (.pair (.fst .v1) .v2) .v0))
          (.caseSum (.fst .v0)
            (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
                (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v3))
              (.ret (.inl (.pair (.fst .v1) (.pair (.pair (.snd .v1) .v0) (.snd .v2))))))
            (.ret (.inr (.pair (.fst .v0)
              (.pair (.fst (.snd .v0)) (.pair (.pair (.snd (.snd .v0)) (.snd .v3)) (.snd .v1)))))) :
            Comp pqAtomicOps pqAuthPrimIface _ (CpaPreOutTy S)))))
      (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun v => match v with
        | .inl (r, s') => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n ∧ CpaHonestSt s'
        | .inr (ch, pv, s') => cpaChOK n ch ∧ CpaHonestPause t ch pv s') := by
  apply GsuppOK.letC; apply GsuppOK.letC
  refine GsuppOK.bind
    (GsuppOK.liftPrim1 (n := n) (r := _root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaPreTy.prod idealShadowTy)
      (P := fun (out : (_root_.SignalPqxdh.Security.ReductionDsl.AuthAead.cpaPreTy.prod idealShadowTy).denote) =>
        match out.1 with
        | .inl (resp, cs') => RespFit t resp ∧ CkFhstInv cs'.2.2 ∧ CpaShadowInv out.2
        | .inr (ch, pl, cs') => cpaChOK n ch ∧ CpaPayloadInv t ch pl ∧ CkFhstInv cs'.2.2 ∧ CpaShadowInv out.2)
      _ _ _ ?_) (fun out hout => ?_)
  · refine legWP_letas (projVal cpaStTy s.1.1) rfl <| legWP_letas (projVal sendQTy xv) rfl <|
      legWP_letas (projVal idealShadowTy s.2) rfl <| legWP_letas (projVal cpaStTy s.1.1).1 rfl <|
      legWP_letas (projVal cpaStTy s.1.1).2.1 rfl <| legWP_letas (projVal cpaStTy s.1.1).2.2 rfl ?_
    refine legWP_bindV
      (legWP_peel6 (legWP_cpaSendSlotKB (S := S) (K_on := F.K_on) (K_ro := F.K_ro)
        (opk := opk) (allowPause := true) (s0 := projVal cpaStTy s.1.1)
        (x0 := projVal sendQTy xv) (sh0 := projVal idealShadowTy s.2) t hq hm0_9 hm1_9 hSt.1 hSt.2.1))
      fun rs hrs => legWP_letas rs.1 rfl <| legWP_caseSumV
        (fun d hd => by simp only [eval_v_refl, Env.get] at hd; rw [hd] at hrs; exact ⟨hrs.1, hrs.2.1, hrs.2.2⟩)
        (fun p hp => by simp only [eval_v_refl, Env.get] at hp; rw [hp] at hrs; exact ⟨hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2⟩)
  · refine GsuppOK.caseSum (fun d hd => ?_) (fun p hp => ?_)
    · change out.1 = .inl d at hd
      have hout' : RespFit t (projVal authRT d.1) ∧ CkFhstInv (projVal authHybridStateFixedTy d.2.2.2) ∧
          CpaShadowInv (projVal idealShadowTy out.2) := by simpa [projVal, hd] using hout
      refine GsuppOK.bind (GsuppOK.syncRoBoth F.K_cap _ _ _ _ hSt.2.2 ?_ ?_)
        (fun _ hboth' => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht d.1 hout'.1, hout'.2.1, hout'.2.2, hboth'⟩)
      · erw [eval_fixedRoCacheE]; exact hout'.2.1.ro_ok
      · erw [eval_fixedRootRoCacheE]; exact hout'.2.1.root_ok
    · change out.1 = .inr p at hp
      have hout' : cpaChOK n p.1 ∧ CpaPayloadInv t p.1 (projVal cpaPayloadTy p.2.1) ∧
          CkFhstInv (projVal authHybridStateFixedTy p.2.2.2.2) ∧ CpaShadowInv (projVal idealShadowTy out.2) := by
        simpa [projVal, hp] using hout
      exact GsuppOK.ret ⟨hout'.1, ⟨hout'.2.2.1, hout'.2.2.2, hSt.2.2⟩, hout'.2.1⟩

private theorem cpaSendPostArm_honest {S : Setup} {F : AuthKindFuels} {opk : Bool} {n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (xv : authSendQAtomicTy.denote) (s : CpaSt.denote) (hSt : CpaHonestSt s)
    (hq : (∃ u i bu, t = .sendOPK u i bu (projVal sendQTy xv).2.2.2.1 (projVal sendQTy xv).2.2.2.2) ∨
      (∃ u i bu, t = .sendNoOPK u i bu (projVal sendQTy xv).2.2.2.1 (projVal sendQTy xv).2.2.2.2))
    (hm0_9 : 9 * (projVal sendQTy xv).2.2.2.1.length ≤ n)
    (hm1_9 : 9 * (projVal sendQTy xv).2.2.2.2.length ≤ n) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (shadowBindC (t := embedTy (.prod authRespTy cpaStTy))
        (liftAuthPrim1
          (letV (.fst (.fst (.var .zero))) fun cs => letV (.snd (.fst (.var (.succ .zero)))) fun x =>
           letV (.snd (.var (.succ (.succ .zero)))) fun sh => letV (.fst (v cs)) fun idx =>
           letV (.fst (.snd (v cs))) fun ns => letV (.snd (.snd (v cs))) fun fhst =>
           bindV (cpaSendSlotKB S F.K_on F.K_ro opk false idx ns fhst x sh) fun rs =>
           letV (.fst (v rs)) fun r =>
           caseSumV (v r)
             (fun d => .ret (.pair (.pair (.fst (v d)) (.pair (v idx) (.snd (v d)))) (.snd (v rs))))
             (fun _ => .ret (.pair (.pair aNone (.pair (v idx) (.pair (v ns) (v fhst)))) (.snd (v rs)))))
          (.pair (.pair (.fst .v1) .v0) .v2))
        (.bind (syncRoBothC F.K_cap (fixedRoCacheE (.snd (.snd (.snd .v0))))
            (fixedRootRoCacheE (.snd (.snd (.snd .v0)))) (.snd .v2))
          (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0)))))
      (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CpaHonestSt vr.2) := by
  refine GsuppOK.shBindC
    (R₀ := fun (out : (Ty.prod (embedTy (.prod authRespTy cpaStTy)) shA).denote) =>
      RespFit t (projVal authRT out.1.1) ∧ CkFhstInv (projVal authHybridStateFixedTy out.1.2.2.2) ∧
      CpaShadowInv (projVal idealShadowTy out.2))
    (GsuppOK.liftPrim1 (n := n) (r := .prod (.prod authRespTy cpaStTy) idealShadowTy)
      (P := fun (out : (Ty.prod (.prod authRespTy cpaStTy) idealShadowTy).denote) =>
        RespFit t out.1.1 ∧ CkFhstInv out.1.2.2.2 ∧ CpaShadowInv out.2) _ _ _ ?_) (fun out hout => ?_)
  · refine legWP_letas (projVal cpaStTy s.1.1) rfl <| legWP_letas (projVal sendQTy xv) rfl <|
      legWP_letas (projVal idealShadowTy s.2) rfl <| legWP_letas (projVal cpaStTy s.1.1).1 rfl <|
      legWP_letas (projVal cpaStTy s.1.1).2.1 rfl <| legWP_letas (projVal cpaStTy s.1.1).2.2 rfl ?_
    refine legWP_bindV
      (legWP_peel6 (legWP_cpaSendSlotKB (S := S) (K_on := F.K_on) (K_ro := F.K_ro)
        (opk := opk) (allowPause := false) (s0 := projVal cpaStTy s.1.1)
        (x0 := projVal sendQTy xv) (sh0 := projVal idealShadowTy s.2) t hq hm0_9 hm1_9 hSt.1 hSt.2.1))
      fun rs hrs => legWP_letas rs.1 rfl <| legWP_caseSumV
        (fun d hd => by simp only [eval_v_refl, Env.get] at hd; rw [hd] at hrs; exact ⟨hrs.1, hrs.2.1, hrs.2.2⟩)
        (fun p hp => by simp only [eval_v_refl, Env.get] at hp; rw [hp] at hrs; exact nomatch hrs.1)
  · refine GsuppOK.bind (GsuppOK.syncRoBoth F.K_cap _ _ _ _ hSt.2.2 ?_ ?_)
      (fun _ hboth' => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht out.1.1 hout.1, hout.2.1, hout.2.2, hboth'⟩)
    · erw [eval_fixedRoCacheE]; exact hout.2.1.ro_ok
    · erw [eval_fixedRootRoCacheE]; exact hout.2.1.root_ok

private theorem cpaKindInit_honest (S : Setup) (b : QueryBudget) :
    GsuppOK pqAuthPrimIface HonestPrimAns (shadowInitC (cpaKindInitC S b) .nil)
      (Env.cons (t := .unit) () .nil) (fun (v0 : (Ty.unit.prod CpaSt).denote) => CpaHonestSt v0.2) := by
  have hwp : LegWP (pullAns HonestPrimAns) (LegDomShort 0 0 0) (cpaInitC S b.q_total)
      (.cons () .nil) (fun q => CkFhstInv q.2.2.2) := by
    dsimp only [cpaInitC, bindV, samplePrim, LegWP, Expr.eval, Env.get, v]
    exact fun _ _ => ckFhstInv_empty _ _
  unfold shadowInitC cpaKindInitC
  refine GsuppOK.bind
    (R := fun p : (Ty.prod .unit (.prod (embedTy cpaStTy) roBothAvlTy)).denote =>
      CkFhstInv (projVal authHybridStateFixedTy p.2.1.2.2) ∧ ∃ L m hBnd, RoBothAvlInv L m hBnd p.2.2)
    (GsuppOK.bind (GsuppOK.mapPrim (cpaInitC S b.q_total) (.cons () .nil) rfl hwp)
      (fun u0 hu0 => GsuppOK.ret ⟨hu0, 0, 0, 0, roBothAvlInv_empty 0 (.cons u0 (Env.cons (t := .unit) () .nil))⟩))
    (fun _ hp => GsuppOK.ret ⟨hp.1, fun _ h => False.elim (List.not_mem_nil h), hp.2⟩)

private theorem cpaHandle_step_common {S : Setup} {F : AuthKindFuels} {n : ℕ} {out : Ty pqAtomicSig}
    (hn : authWireMin ≤ n) (s : CpaSt.denote) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (hSt : CpaHonestSt s) {P : out.denote → Prop}
    (wrap : ∀ {a : Ty pqAtomicSig}, Comp pqAtomicOps pqAuthPrimIface [a, CpaSt, (authCodec S).Q]
      (.prod (authCodec S).R CpaSt) → Comp pqAtomicOps pqAuthPrimIface [a, CpaSt, (authCodec S).Q] out)
    (hWrap : ∀ {a : Ty pqAtomicSig} {m : Comp pqAtomicOps pqAuthPrimIface [a, CpaSt, (authCodec S).Q]
        (.prod (authCodec S).R CpaSt)} {xv : a.denote},
      GsuppOK pqAuthPrimIface HonestPrimAns m (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil)))
        (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CpaHonestSt vr.2) →
      GsuppOK pqAuthPrimIface HonestPrimAns (wrap m)
        (.cons xv (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, CpaSt, (authCodec S).Q] out)
    (h4 : ∀ u i bu m0 m1, t = .sendOPK u i bu m0 m1 → 9 * m0.length ≤ n → 9 * m1.length ≤ n →
      GsuppOK pqAuthPrimIface HonestPrimAns a4
        (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P)
    (h5 : ∀ u i bu m0 m1, t = .sendNoOPK u i bu m0 m1 → 9 * m0.length ≤ n → 9 * m1.length ≤ n →
      GsuppOK pqAuthPrimIface HonestPrimAns a5
        (.cons (embedVal sendQTy (u.val, (i.val, (bundleV bu, (m0, m1))))) (.cons s (.cons ((authCodec S).qenc t) .nil))) P) :
    GsuppOK pqAuthPrimIface HonestPrimAns
      (dispatchAuthQ (Γ := [CpaSt, (authCodec S).Q]) (out := out) (.var (.succ .zero))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst u => initPrin1KeyFixedKB F fhst u))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst u => corruptFixedKB F fhst u))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst x => genSpkFixedKB F fhst x))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst x => genOpkFixedKB F fhst x))))
        a4 a5
        (wrap (cpaRecvArmC S F true))
        (wrap (cpaRecvArmC S F false))
        (wrap (shadowArmC (.bind
          (roFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
        (wrap (shadowArmC (.bind
          (roRootFixedShadowArmC aiAuthPrim F.K_cap (.pair (.snd (.snd (.fst .v1))) (.snd .v1)) .v0)
          (.ret (.pair (.fst .v0) (cpaRebuildE (.fst .v2) (.snd .v0)))))))
        (wrap (shadowArmC (.ret (.pair (.inl .unit) .v1))))
        (wrap (shadowArmC (cpaBaseArmC S (fun fhst sk => registerFixedKB fhst sk)))))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) P := by
  have hShort := authQ_send_recv_short t ht
  refine GsuppOK.dispAuthQ (out := out) s t _ _ _ _ _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u rfl; exact hWrap (cpaBaseArm_honest (arg := .nat) _ hn (.initPrin u) ht u.val s _ hSt (legWP_initPrinKB u _ hSt.1))
  · rintro u rfl; exact hWrap (cpaBaseArm_honest (arg := .nat) _ hn (.corruptIK u) ht u.val s _ hSt (legWP_corruptKB u _ hSt.1))
  · rintro u j rfl; exact hWrap (cpaBaseArm_honest (arg := .prod .nat .nat) _ hn (.genSPK u j) ht (u.val, j.val) s _ hSt (legWP_genSpkKB u j _ hSt.1))
  · rintro u j o rfl; exact hWrap (cpaBaseArm_honest (arg := .prod .nat (.prod .nat .nat)) _ hn (.genOPK u j o) ht (u.val, (j.val, o.val)) s _ hSt (legWP_genOpkKB u j o _ hSt.1))
  · rintro u i bu m0 m1 rfl
    have ⟨hm0, hm1⟩ := hShort.1 u i bu m0 m1 rfl; have := Nat.mul_div_le n 9
    exact h4 u i bu m0 m1 rfl (by omega) (by omega)
  · rintro u i bu m0 m1 rfl
    have ⟨hm0, hm1⟩ := hShort.2.1 u i bu m0 m1 rfl; have := Nat.mul_div_le n 9
    exact h5 u i bu m0 m1 rfl (by omega) (by omega)
  · rintro u j o msg rfl
    have ⟨hpqr, hct⟩ := hShort.2.2.1 u j o msg rfl
    exact hWrap (cpaRecvArm_honest hn (.recvOPK u j o msg) ht _ s _ hSt (by
      rw [projVal_embedVal]; exact legWP_cpaRecvKC (.recvOPK u j o msg) msg rfl (Or.inl ⟨u, j, o, rfl⟩)
        (hpqr.trans (Nat.div_le_self n 9)) (hct.trans (Nat.div_le_self n 9)) hSt.1 hSt.2.1))
  · rintro u j l msg rfl
    have ⟨hpqr, hct⟩ := hShort.2.2.2 u j l msg rfl
    exact hWrap (cpaRecvArm_honest hn (.recvNoOPK u j l msg) ht _ s _ hSt (by
      rw [projVal_embedVal]; exact legWP_cpaRecvKC (.recvNoOPK u j l msg) msg rfl (Or.inr ⟨u, j, l, rfl⟩)
        (hpqr.trans (Nat.div_le_self n 9)) (hct.trans (Nat.div_le_self n 9)) hSt.1 hSt.2.1))
  · rintro sec rfl; exact hWrap (cpaRoArm_honest hn sec ht s _ hSt)
  · rintro rk dh rfl; exact hWrap (cpaRoRootArm_honest hn rk dh ht s _ hSt)
  · rintro rfl
    exact hWrap (GsuppOK.shArmC (R := fun out => out = (Sum.inl (), s.1)) (GsuppOK.ret rfl)
      (fun _ hout => by rcases hout with rfl; exact ⟨encode_rdec_le_of_respFit hn .revealDhSecrets ht (Sum.inl ()) trivial, hSt⟩))
  · rintro sk rfl; exact hWrap (cpaBaseArm_honest (arg := B 32) _ hn (.registerKey sk) ht sk s _ hSt (legWP_registerKB sk _ hSt.1))

private theorem cpaKindHandlePre_honest {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (hn : authWireMin ≤ n) (s : CpaSt.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : CpaHonestSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (cpaKindHandlePreC S F)
      (.cons s (.cons ((authCodec S).qenc t) .nil))
      (fun vr => match vr with
        | .inl (r, s') => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n ∧ CpaHonestSt s'
        | .inr (ch, pv, s') => cpaChOK n ch ∧ CpaHonestPause t ch pv s') := by
  unfold cpaKindHandlePreC
  exact cpaHandle_step_common (out := CpaPreOutTy S) hn s t ht hSt
    (fun m => Comp.bind m (.ret (.inl .v0))) (fun hm => GsuppOK.bind hm fun _ hvr => GsuppOK.ret hvr)
    _ _
    (fun u i bu m0 m1 hu h09 h19 => by
      cases hu; exact cpaSendPreArm_honest hn (.sendOPK u i bu m0 m1) ht _ s hSt
        (by rw [projVal_embedVal]; exact Or.inl ⟨u, i, bu, rfl⟩)
        (by rw [projVal_embedVal]; exact h09) (by rw [projVal_embedVal]; exact h19))
    (fun u i bu m0 m1 hu h09 h19 => by
      cases hu; exact cpaSendPreArm_honest hn (.sendNoOPK u i bu m0 m1) ht _ s hSt
        (by rw [projVal_embedVal]; exact Or.inr ⟨u, i, bu, rfl⟩)
        (by rw [projVal_embedVal]; exact h09) (by rw [projVal_embedVal]; exact h19))

private theorem cpaKindResume_honest {S : Setup} {n : ℕ}
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (ch : Bytes × Bytes × Bytes) (pv : (embedTy cpaPayloadTy).denote) (s : CpaSt.denote)
    (hPause : CpaHonestPause t ch pv s) (x₂ : Option Bytes) (hx₂ : CpaIn₂Honest ch x₂) :
    GsuppOK pqAuthPrimIface HonestPrimAns (cpaKindResumeC S)
      (.cons s (.cons pv (Env.cons (t := .opt (PB authMaxWireLen)) x₂ .nil)))
      (fun vr0 => (BitCodec.encode ((authCodec S).rdec t vr0.1)).length ≤ n ∧ CpaHonestSt vr0.2) := by
  have hwp := legWP_cpaResumeHC (n := n)
    (cs0 := projVal cpaStTy s.1.1) (sh0 := projVal idealShadowTy s.2)
    (pl0 := projVal cpaPayloadTy pv) (x₂ := projVal (.opt (B authMaxWireLen)) x₂)
    t ch hPause.1.1 hPause.1.2.1 hPause.2
    (fun ct hct => by cases x₂ with | none => cases hct | some ct0 => cases Option.some.inj hct; exact hx₂ ct0 rfl)
  have hEnv : embedEnv (.cons (projVal cpaStTy s.1.1, projVal idealShadowTy s.2)
      (.cons (projVal cpaPayloadTy pv) (.cons (projVal (.opt (B authMaxWireLen)) x₂) .nil))) =
      Env.cons (t := embedTy (.prod cpaStTy idealShadowTy)) (s.1.1, s.2)
        (Env.cons (t := embedTy cpaPayloadTy) pv (Env.cons (t := embedTy (.opt (B authMaxWireLen))) x₂ .nil)) := by
    have h1 : embedVal (.prod cpaStTy idealShadowTy)
        (projVal cpaStTy s.1.1, projVal idealShadowTy s.2) = (s.1.1, s.2) :=
      embedVal_projVal (.prod cpaStTy idealShadowTy) (s.1.1, s.2)
    have h2 := embedVal_projVal cpaPayloadTy pv; have h3 := embedVal_projVal (.opt (B authMaxWireLen)) x₂
    simp only [embedEnv, h1, h2, h3]
  unfold cpaKindResumeC
  exact GsuppOK.bind (GsuppOK.letC (GsuppOK.skipShadow (σH := CpaSt) (GsuppOK.mapPrim cpaResumeHC _ hEnv hwp)))
    fun out hout => GsuppOK.ret ⟨encode_rdec_le_of_respFit hn t ht out.1 hout.1, hout.2.1, hout.2.2, hPause.1.2.2⟩

private theorem cpaKindHandlePost_honest {S : Setup} {F : AuthKindFuels} {n : ℕ}
    (hn : authWireMin ≤ n) (s : CpaSt.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : CpaHonestSt s) :
    GsuppOK pqAuthPrimIface HonestPrimAns (cpaKindHandlePostC S F)
      (.cons s (.cons ((authCodec S).qenc t) .nil))
      (fun vr => (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ CpaHonestSt vr.2) := by
  unfold cpaKindHandlePostC
  exact cpaHandle_step_common (out := (authCodec S).R.prod CpaSt) hn s t ht hSt id id _ _
    (fun u i bu m0 m1 hu h09 h19 => by
      cases hu; exact cpaSendPostArm_honest hn (.sendOPK u i bu m0 m1) ht _ s hSt
        (by rw [projVal_embedVal]; exact Or.inl ⟨u, i, bu, rfl⟩)
        (by rw [projVal_embedVal]; exact h09) (by rw [projVal_embedVal]; exact h19))
    (fun u i bu m0 m1 hu h09 h19 => by
      cases hu; exact cpaSendPostArm_honest hn (.sendNoOPK u i bu m0 m1) ht _ s hSt
        (by rw [projVal_embedVal]; exact Or.inr ⟨u, i, bu, rfl⟩)
        (by rw [projVal_embedVal]; exact h09) (by rw [projVal_embedVal]; exact h19))

/-! ## 3. Opaque Top-Level `canonAuCpaR2` Honest-Run Exports (`CpaHonestStTop`, `CpaHonestPauseTop`) -/

attribute [local irreducible] wireEval

def CpaHonestStTop {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w) :
    (canonAuCpaR2 S b w hw).σ.denote → Prop := CpaHonestSt

def CpaHonestPauseTop {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (t : AuthQuery S) (ch : Bytes × Bytes × Bytes) :
    (canonAuCpaR2 S b w hw).π.denote → (canonAuCpaR2 S b w hw).σ.denote → Prop := CpaHonestPause t ch

theorem cpaHonest_init {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    (x : Unit) (vr : (Ty.unit.prod (canonAuCpaR2 S b w hw).σ).denote)
    (hv : vr ∈ gsupp (auCpaJ w hw) HonestPrimAns
      (wireEval (canonAuCpaR2 S b w hw).init (.cons x .nil))) :
    @CpaHonestStTop S b w hw vr.2 := by
  cases x
  exact (cpaKindInit_honest S b).run
    (gsupp_canonAuCk_subset hw (aeadCpa1KeyKindProgH S b).init (cpaH_inRange S b).init
      (Env.cons (t := .unit) () .nil) hv)

theorem cpaHonest_chDone {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonAuCpaR2 S b w hw).σ.denote) (c : Bool)
    (ch : Bytes × Bytes × Bytes)
    (hv : ch ∈ gsupp (auCpaJ w hw) HonestPrimAns
      (wireEval (canonAuCpaR2 S b w hw).chDone (.cons s (.cons c .nil)))) :
    cpaChOK n ch :=
  cpa_chCD S b hw HonestPrimAns (le_trans (by unfold authWireMin; decide : 9 ≤ authWireMin) hn) s c ch hv

theorem cpaHonest_pre {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonAuCpaR2 S b w hw).σ.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : @CpaHonestStTop S b w hw s)
    (vr : (((authCodec S).R.denote × (canonAuCpaR2 S b w hw).σ.denote) ⊕
      ((Bytes × Bytes × Bytes) × (canonAuCpaR2 S b w hw).π.denote × (canonAuCpaR2 S b w hw).σ.denote)))
    (hv : vr ∈ gsupp (auCpaJ w hw) HonestPrimAns
      (wireEval (canonAuCpaR2 S b w hw).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    match vr with
    | .inl (r, s') => (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n ∧ @CpaHonestStTop S b w hw s'
    | .inr (ch, pv, s') => cpaChOK n ch ∧ @CpaHonestPauseTop S b w hw t ch pv s' := by
  have h0 := (cpaKindHandlePre_honest (F := AuthKindFuels.ofBudget S b) hn s t ht hSt).run
    (gsupp_canonAuCk_subset hw (aeadCpa1KeyKindProgH S b).handlePre (cpaH_inRange S b).handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hv)
  rcases vr with ⟨r, s'⟩ | ⟨ch, pv, s'⟩ <;> exact h0

private theorem gsupp_reSampR2_canon_resume {w : ℕ} (hw : 0 < w)
    {κ : Type} {G : _root_.OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : _root_.ReductionDsl.TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out)
    (hRange : QueriesIn (AuthPTagInRange tightWidths) R.resume) (ρ : Env [R.σ, R.π, rIn2]) :
    gsupp (auCpaJ w hw) HonestPrimAns
      (wireEval (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R)).resume ρ) ⊆
      gsupp pqAuthPrimIface HonestPrimAns (wireEval R.resume ρ) :=
  gsupp_canonAuCk_subset hw R.resume hRange ρ

theorem cpaHonest_res {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (ch : Bytes × Bytes × Bytes) (pv : (canonAuCpaR2 S b w hw).π.denote)
    (s : (canonAuCpaR2 S b w hw).σ.denote) (hPause : @CpaHonestPauseTop S b w hw t ch pv s)
    (x₂ : Option Bytes) (hx₂ : CpaIn₂Honest ch x₂)
    (vr : ((authCodec S).R.prod (canonAuCpaR2 S b w hw).σ).denote)
    (hv : vr ∈ gsupp (auCpaJ w hw) HonestPrimAns
      (wireEval (canonAuCpaR2 S b w hw).resume (.cons s (.cons pv (.cons x₂ .nil))))) :
    (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ @CpaHonestStTop S b w hw vr.2 :=
  (cpaKindResume_honest hn t ht ch pv s hPause x₂ hx₂).run
    (gsupp_reSampR2_canon_resume hw (aeadCpa1KeyKindProgH S b) (cpaH_inRange S b).resume
      (.cons s (.cons pv (.cons x₂ .nil))) hv)

theorem cpaHonest_post {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (hn : authWireMin ≤ n) (s : (canonAuCpaR2 S b w hw).σ.denote) (t : AuthQuery S)
    (ht : ((authGame S).encQ t).length ≤ n) (hSt : @CpaHonestStTop S b w hw s)
    (vr : ((authCodec S).R.prod (canonAuCpaR2 S b w hw).σ).denote)
    (hv : vr ∈ gsupp (auCpaJ w hw) HonestPrimAns
      (wireEval (canonAuCpaR2 S b w hw).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))) :
    (BitCodec.encode ((authCodec S).rdec t vr.1)).length ≤ n ∧ @CpaHonestStTop S b w hw vr.2 :=
  (cpaKindHandlePost_honest (F := AuthKindFuels.ofBudget S b) hn s t ht hSt).run
    (gsupp_canonAuCk_subset hw (aeadCpa1KeyKindProgH S b).handlePost (cpaH_inRange S b).handlePost
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hv)

end HonestGsuppAndTop

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthCpaHonest
