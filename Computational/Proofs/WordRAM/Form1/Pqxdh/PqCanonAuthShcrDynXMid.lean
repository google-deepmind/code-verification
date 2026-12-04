/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX  -- proof-setup: allow-public-import

/-!
# Mid-Stage Monadic `AuthHs` `dynX` & Guarded-Support Helpers (`PqCanonAuthShcrDynXMid`)

Untrusted, proof-side only (`Computational/Proofs/`). Factors out the composite `AuthHs` monadic
helpers (`gsupp_rootRoC`, `findHonestC`/`HC`, `isAdvRegC`, `isGameSpkC`/`HC`, `isGameOpkC`/`HC`,
`koskBundleOkC`/`HC`, `koskSenderOkC`, `resolveSigPkC`/`HC`, `checkSigsC`/`HC`, `preCheckC`/`HC`,
`tryPauseC`, `shcrFinishSendKC`, and `shcrFinC`) on top of `PqCanonAuthShcrDynX`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid

open _root_.ReductionDsl (Comp Env Expr Ty Var bits)
open _root_.SignalPqxdh (Bytes QueryBudget Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag)
open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security.ReductionDsl (authRespTy authStateTy preKeyBundleTy
  principalEntryTy sessionIdTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (Ext FinTy SCS aNone aSendFresh aSendUnfresh
  anyMV bindV buIkB buOpkB buPqspkB buPqspkId buSpkB buSpkId buildSecretsE bytes2Eq caseOptV
  checkSigsC checkSigsHC eAny eCaseOpt eFind encEC encKEM findHonestC findHonestHC findMV
  firstMsgADE getDBytes hdMk hkdfOrRoC isAdvRegC isGameOpkC isGameOpkHC isGameSpkC isGameSpkHC
  koskBundleOkC koskBundleOkHC koskSenderOkC letV natEq optFst optSnd pauseTy pdBu pdM0 pdM1 pdSid
  pdUI peCorrupted peIkAPk peSecIKA0 preCheckC preCheckHC resolveSigPkC resolveSigPkHC rootRoC
  sbPqspkPk sbSpkPk scBase scCnt scSIdx seMk sendQTy shcrFinC shcrStTy stMk stOpks stPrin stRoot
  stSess stSpks stUpd stUsedS tryPauseC v)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedCtx embedTy mapExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsHs
  (shcrFinishSendKC)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (InGsuppL ShcrBaseKeyBounds
  ShcrPauseKeyBounds ShcrStKeyBounds ansG buildSecretsCost dynX_hkdfOrRoC_true_le
  dynX_q_aeadEnc_le dynX_q_chainKdfNext_le dynX_q_chainKdfSeed_le dynX_q_deriveMsgKeys_le
  dynX_q_pow8_le dynX_q_sigVerify1569_le dynX_q_sigVerify33_le dynX_q_spqrInitSend_le
  dynX_q_x25519Base_le dynX_q_x25519_le dynX_rootRoC_le dynX_trL_anyM_fuel_le dynX_trL_bind_le
  dynX_trL_bind_le_add dynX_trL_bind_zero_tail dynX_trL_caseOpt_zero dynX_trL_findM_fuel_le
  dynX_trL_ite_le dynX_trL_ite_zero dynX_trL_letV_le' dynX_trL_letV_zero dynX_trL_letV_zero'
  dynX_trL_ret_le envConsL eval_buildSecretsE_len_le eval_encEC_len_le eval_encKEM_len_le
  eval_firstMsgADE_len_le eval_getDBytes_len_le eval_mapExpr_eCaseOpt eval_mapExpr_fst
  eval_mapExpr_ite eval_mapExpr_none eval_mapExpr_pair eval_mapExpr_snd eval_mapExpr_some
  eval_mapExpr_v_step eval_mapExpr_v_vz ewL ewL_and ewL_anyB_fuel_le ewL_bool ewL_buildSecretsE_le
  ewL_bytesBeq_left_le ewL_bytesBeq_right_le ewL_caseOpt_zero ewL_encEC_le ewL_encKEM_le
  ewL_eq_zero_of_noOp ewL_firstMsgADE_le ewL_fst ewL_getDBytes_le ewL_not ewL_optSnd_eq ewL_pair
  ewL_sendGuardE_eq_zero ewL_snd ewL_v firstMsgADCost firstMsgADLen gsupp_hkdfOrRoC_true
  gsupp_q_aeadEnc_len gsupp_q_chainKdfNext_len gsupp_q_chainKdfSeed_len gsupp_q_deriveMsgKeys_len
  gsupp_q_pow8_len gsupp_q_spqrInitSend_len gsupp_q_x25519Base_len gsupp_q_x25519_len
  gsupp_sampleBytes32_len gsupp_trL_findM_some hkdfOrRoCost inGsuppL_bind inGsuppL_caseOpt
  inGsuppL_ite inGsuppL_letV' inGsuppL_ret inGsuppL_ret_none inGsuppL_ret_some lIface lOps lSig
  legacyNoOpB mapExpr_eFind_mem mapExpr_findB_mem mem_gsupp_trL_bind mem_gsupp_trL_caseOpt
  mem_gsupp_trL_letV mem_gsupp_trL_ret not_some_eq_none pauseValTy pbytesConsCost pbytesEqCost
  pbytesLenCost pbytesLitCost pqAuthBitsSiteD qBits1 qBits2 qBits3 qBitsAead qBitsOpt2 rootRoCost
  shcrValTy stValTy trL transport_prop)

@[simp] private theorem pnat_val_32 : ((32 : ℕ+) : ℕ) = 32 := rfl
@[simp] private theorem pnat_val_1568 : ((1568 : ℕ+) : ℕ) = 1568 := rfl
@[simp] private theorem pnat_val_4096 : ((4096 : ℕ+) : ℕ) = 4096 := rfl
@[simp] private theorem pnat_val_msg : (authMaxMsgLen : ℕ) = 4096 := rfl

local macro "pnat_omega" : tactic => `(tactic| (
  try simp only [PNat.add_coe, pnat_val_32, pnat_val_1568, pnat_val_4096, pnat_val_msg,
    List.length_cons, List.length_nil, Nat.reduceAdd]
  omega))

local macro "shcr_ev" h:term : tactic => `(tactic|
  simpa only [eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd,
    eval_mapExpr_v_step, eval_mapExpr_v_vz] using $h)

local macro "shcr_evf" x:ident "," h:term : tactic => `(tactic|
  simpa only [$x:ident, eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd,
    eval_mapExpr_v_step, eval_mapExpr_v_vz] using $h)

abbrev roDrLTy : Ty lSig :=
  .prod (.prod (B 32) (.prod (B 32) (B 32)))
    (.list (.prod (B 192) (.prod (B 32) (.prod (B 32) (B 32)))))
abbrev rtOutLTy : Ty lSig :=
  .prod (.prod (B 32) (B 32)) (.list (.prod (.prod (B 32) (B 32)) (.prod (B 32) (B 32))))

/-! ### Cost Polynomials & Response Specification -/

/-- Unhoisted `findHonestC` cost (`min K S.N_dh ≤ K` iterations). -/
@[expose] def findHonestCost (w K Lik L_ecPk capPow8 : Nat) : Nat :=
  K * (qBits1 w Lik capPow8 + (qBits1 w L_ecPk capPow8 + pbytesEqCost w 32 32 (capPow8 / 9)))

/-- Hoisted `findHonestHC` cost (`pow8 ik` computed ONCE outside the scan). -/
@[expose] def findHonestHCost (w K Lik L_ecPk capPow8 : Nat) : Nat :=
  qBits1 w Lik capPow8 + K * (qBits1 w L_ecPk capPow8 + pbytesEqCost w 32 32 (capPow8 / 9))

/-- `isAdvRegC` cost (`pow8 pk` once + `K` `bytesBeq`s bounded by `capPow8 / 9`). -/
@[expose] def isAdvRegCost (w K Lpk capPow8 : Nat) : Nat :=
  qBits1 w Lpk capPow8 + K * pbytesEqCost w 32 32 (capPow8 / 9)

@[expose] def isGameSpkCost (w K Lpk L_ecPk capPow8 : Nat) : Nat :=
  K * (qBits1 w L_ecPk capPow8 + (qBits1 w Lpk capPow8 + pbytesEqCost w 32 32 (capPow8 / 9)))
@[expose] def isGameSpkHCost (w K Lpk L_ecPk capPow8 : Nat) : Nat :=
  qBits1 w Lpk capPow8 + K * (qBits1 w L_ecPk capPow8 + pbytesEqCost w 32 32 (capPow8 / 9))
@[expose] def isGameOpkCost (w K Lpk L_ecPk capPow8 : Nat) : Nat := isGameSpkCost w K Lpk L_ecPk capPow8
@[expose] def isGameOpkHCost (w K Lpk L_ecPk capPow8 : Nat) : Nat := isGameSpkHCost w K Lpk L_ecPk capPow8

@[expose] def koskBundleOkCost (w K L_qIk L_qSpk L_qOpk L_ecPk capPow8 : Nat) : Nat :=
  findHonestCost w K L_qIk L_ecPk capPow8 + (isAdvRegCost w K L_qIk capPow8 +
    (isGameSpkCost w K L_qSpk L_ecPk capPow8 + (isAdvRegCost w K L_qSpk capPow8 +
      (isGameOpkCost w K L_qOpk L_ecPk capPow8 + isAdvRegCost w K L_qOpk capPow8))))

@[expose] def koskBundleOkHCost (w K L_qIk L_qSpk L_qOpk L_ecPk capPow8 : Nat) : Nat :=
  findHonestHCost w K L_qIk L_ecPk capPow8 + (isAdvRegCost w K L_qIk capPow8 +
    (isGameSpkHCost w K L_qSpk L_ecPk capPow8 + (isAdvRegCost w K L_qSpk capPow8 +
      (isGameOpkHCost w K L_qOpk L_ecPk capPow8 + isAdvRegCost w K L_qOpk capPow8))))

@[expose] def koskSenderOkCost (w K Lik L_ecPk capPow8 : Nat) : Nat :=
  findHonestCost w K Lik L_ecPk capPow8 + isAdvRegCost w K Lik capPow8

@[expose] def resolveSigPkCost (w K Lik L_ecPk capPow8 : Nat) : Nat := findHonestCost w K Lik L_ecPk capPow8
@[expose] def resolveSigPkHCost (w K Lik L_ecPk capPow8 : Nat) : Nat := findHonestHCost w K Lik L_ecPk capPow8

@[expose] def checkSigsCost (w K L_qIk L_qSpk L_qPqspk L_qSig L_ecPk capPow8 capVer : Nat) : Nat :=
  resolveSigPkCost w K L_qIk L_ecPk capPow8 +
  ((pbytesConsCost 32 L_qSpk + 6 + qBits3 w (max L_qIk L_ecPk) (L_qSpk + 1) L_qSig capVer) +
   (pbytesConsCost 1568 L_qPqspk + qBits3 w (max L_qIk L_ecPk) (L_qPqspk + 1) L_qSig capVer))

@[expose] def checkSigsHCost (w K L_qIk L_qSpk L_qPqspk L_qSig L_ecPk capPow8 capVer : Nat) : Nat :=
  resolveSigPkHCost w K L_qIk L_ecPk capPow8 +
  ((pbytesConsCost 32 L_qSpk + 6 + qBits3 w (max L_qIk L_ecPk) (L_qSpk + 1) L_qSig capVer) +
   (pbytesConsCost 1568 L_qPqspk + qBits3 w (max L_qIk L_ecPk) (L_qPqspk + 1) L_qSig capVer))

@[expose] def preCheckCost (w K L_qIk L_qSpk L_qOpk L_pt L_ecPk capPow8 : Nat) : Nat :=
  2 * pbytesLenCost + (findHonestCost w K L_qIk L_ecPk capPow8 +
    (pbytesEqCost w 4096 4096 L_pt + koskBundleOkCost w K L_qIk L_qSpk L_qOpk L_ecPk capPow8))

@[expose] def preCheckHCost (w K L_qIk L_qSpk L_qOpk L_pt L_ecPk capPow8 : Nat) : Nat :=
  2 * pbytesLenCost + (findHonestHCost w K L_qIk L_ecPk capPow8 +
    (pbytesEqCost w 4096 4096 L_pt + koskBundleOkHCost w K L_qIk L_qSpk L_qOpk L_ecPk capPow8))

@[expose] def tryPauseCost (w K L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_ecPk capPow8 capVer : Nat) : Nat :=
  preCheckCost w K L_qIk L_qSpk L_qOpk L_pt L_ecPk capPow8 +
  checkSigsCost w K L_qIk L_qSpk L_qPqspk L_qSig L_ecPk capPow8 capVer

/-- `shcrFinishSendKC` dynamic cost polynomial (used by BOTH `shcrSendKC` and `shcrResumeKC`). -/
@[expose] def shcrFinishSendCost (w K_on K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_ss L_pt : Nat)
    (capG : AuthPTag → Nat) : Nat :=
  let capX := capG (.inl .x25519); let capXB := capG (.inl .x25519Base)
  let L_dh := capX / 9; let L_xb := capXB / 9
  let L_sec := 32 + L_dh + L_dh + L_dh + L_dh + L_ss
  let capSeed := capG (.inr .chainKdfSeed); let capNext := capG (.inr .chainKdfNext)
  let capSpqr := capG (.inr (.spqrInitSend 32 8192)); let L_spqr := capSpqr / 9
  let capDmk := capG (.inr (.deriveMsgKeys 32)); let L_mk := capDmk / 9
  let capEnc := capG (.inr (.aeadEnc 8318 4096 8184))
  let L_ad := firstMsgADLen L_ecPk L_qIk L_xb L_spqr
  qBits1 w 32 capXB + (qBits2 w 32 L_qSpk capX + (qBits2 w 32 L_qIk capX + (qBits2 w 32 L_qSpk capX +
  ((pbytesLitCost 32 0 + qBits2 w 32 L_qOpk capX) +
  ((buildSecretsCost L_dh L_dh L_dh L_dh L_ss + hkdfOrRoCost w K_ro L_sec) +
  (qBits1 w 32 capXB + (qBits2 w 32 L_qSpk capX + (rootRoCost w K_ro 32 L_dh +
  (qBits1 w 32 capSeed + (qBits1 w 32 capNext + (qBits2 w 32 32 capSpqr +
  (qBitsOpt2 w (capSeed / 9) L_spqr capDmk + (firstMsgADCost L_ecPk L_qIk L_xb L_spqr +
  ((qBitsAead w L_mk L_ad L_pt capEnc + 6) +
  ((K_on * pbytesEqCost w 32 32 L_ecPk + K_on * pbytesEqCost w 1568 1568 L_kemPk) +
   pbytesEqCost w 4096 4096 L_pt)))))))))))))))

/-- Unified response shape & length specification for `shcrFinishSendKC`. -/
@[expose] def ShcrFinishSendRespSpec (capG : AuthPTag → Nat) (uPk sc2 : Bytes)
    (r : (embedTy authRespTy).denote) : Prop :=
  r = .inl () ∨
  (∃ wm, r = .inr (.inr (.inr (.inr (.inr (.inl wm))))) ∧
    wm.1.1 = uPk ∧ wm.1.2.1.length ≤ capG (.inl .x25519Base) / 9 ∧
    wm.1.2.2.2.2.2 = sc2 ∧ wm.2.1.length ≤ capG (.inl .x25519Base) / 9 ∧
    wm.2.2.1.length ≤ capG (.inr (.spqrInitSend 32 8192)) / 9 ∧
    wm.2.2.2.length ≤ capG (.inr (.aeadEnc 8318 4096 8184)) / 9) ∨
  (∃ dr rk ck wm, r = .inr (.inr (.inr (.inr (.inr (.inr (.inl (dr, rk, ck, wm))))))) ∧
    dr.1.length ≤ 32 ∧ dr.2.1.length ≤ 32 ∧ dr.2.2.length ≤ 32 ∧
    rk.length ≤ 32 ∧ ck.length ≤ capG (.inr .chainKdfNext) / 9 ∧
    wm.1.1 = uPk ∧ wm.1.2.1.length ≤ capG (.inl .x25519Base) / 9 ∧
    wm.1.2.2.2.2.2 = sc2 ∧ wm.2.1.length ≤ capG (.inl .x25519Base) / 9 ∧
    wm.2.2.1.length ≤ capG (.inr (.spqrInitSend 32 8192)) / 9 ∧
    wm.2.2.2.length ≤ capG (.inr (.aeadEnc 8318 4096 8184)) / 9)

private structure SendQKeyBounds (L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat)
    (q : (embedTy sendQTy).denote) : Prop where
  ik : q.2.2.1.1.length ≤ L_qIk
  spk : q.2.2.1.2.2.1.length ≤ L_qSpk
  spkSig : q.2.2.1.2.2.2.1.length ≤ L_qSig
  opk : ∀ o, q.2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk
  pqspk : q.2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk
  pqspkSig : q.2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig
  m0 : q.2.2.2.1.length ≤ L_pt
  m1 : q.2.2.2.2.length ≤ L_pt

private theorem ite_ite_len_le {b1 b2 : Bool} {m0 m1 : Bytes} {L : Nat}
    (h0 : m0.length ≤ L) (h1 : m1.length ≤ L) :
    (if b1 = true then (if b2 = true then m1 else m0) else m0).length ≤ L := by
  cases b1 <;> cases b2 <;> assumption

private theorem dh4Opt_len_le {L : Nat} {opt : Option (UInt32 × Bytes)} {dh4 b : Bytes}
    (hdh4 : dh4.length ≤ L) (hb : Option.elim opt none (fun _ => some dh4) = some b) :
    b.length ≤ L := by
  cases opt with
  | none => cases hb
  | some _ => cases Option.some.inj hb; exact hdh4

/-! ### Monadic `dynX` and `gsupp` Proofs -/

section MidBounds
variable {w : Nat} (hw0 : 0 < w) (capG : AuthPTag → Nat)
local notation "AG" => ansG hw0 capG
local notation "DS" => pqAuthBitsSiteD w hw0 capG

theorem gsupp_rootRoC (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (rk dh : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {L_rtKey : Nat}
    (hrk : ((mapExpr rk).eval ρ).length ≤ L_rtKey) (hdh : ((mapExpr dh).eval ρ).length ≤ L_rtKey)
    (hrt : ∀ e ∈ ((mapExpr (v st)).eval ρ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      e.1.1.length ≤ L_rtKey ∧ e.1.2.length ≤ L_rtKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 32)
    {out : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))}
    (hout : out ∈ gsupp _ AG (wireEval (trL hw0 (rootRoC K st rk dh)) ρ)) :
    (out.1.1.length ≤ 32 ∧ out.1.2.length ≤ 32) ∧
    (∀ e ∈ out.2, e.1.1.length ≤ L_rtKey ∧ e.1.2.length ≤ L_rtKey ∧ e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 32) := by
  unfold rootRoC letV caseOptV at hout; dsimp only [Comp.letC] at hout
  rcases mem_gsupp_trL_caseOpt hw0 capG _ _ _ _ (mem_gsupp_trL_letV hw0 capG (.pair rk dh) _ ρ hout) with
    ⟨_, hnone⟩ | ⟨entry, hent, hsome⟩
  · obtain ⟨rk1, hrk1, hout2⟩ := mem_gsupp_trL_bind hw0 capG _ _ _ hnone
    obtain ⟨ck1, hck1, hret⟩ := mem_gsupp_trL_bind hw0 capG _ _ _ hout2
    have hrk1L := (gsupp_sampleBytes32_len hw0 capG _ hrk1).le
    have hck1L := (gsupp_sampleBytes32_len hw0 capG _ hck1).le
    rw [mem_gsupp_trL_ret hw0 capG _ _ hret]
    refine ⟨⟨hrk1L, hck1L⟩, ?_⟩
    rintro e (_ | ⟨_, he⟩)
    · exact ⟨hrk, hdh, hrk1L, hck1L⟩
    · exact hrt e he
  · have he := hrt entry (mapExpr_findB_mem K (stRoot (v st)) _ _ hent)
    rw [mem_gsupp_trL_ret hw0 capG _ _ hsome]
    simp only [stRoot, eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz]
    exact ⟨⟨he.2.2.1, he.2.2.2⟩, hrt⟩

theorem gsupp_hkdfOrRoC_true_32 (K_ro : Nat) {Γ₁ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) [Ext Γ₁ Δ]
    (secE : Expr lOps Δ (B 192)) (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {dr : (embedTy roDrLTy).denote}
    (hdr : InGsuppL hw0 capG (hkdfOrRoC K_ro true st secE) ρ dr) :
    dr.1.1.length ≤ 32 ∧ dr.1.2.1.length ≤ 32 ∧ dr.1.2.2.length ≤ 32 :=
  (gsupp_hkdfOrRoC_true hw0 capG K_ro st secE ρ
    (L_roKey := max L_roKey ((mapExpr secE).eval ρ).length) (Nat.le_max_right _ _)
    (fun e he => ⟨(hst.ro_ok e he).1.trans (Nat.le_max_left _ _), (hst.ro_ok e he).2⟩) hdr.mem).1

theorem gsupp_rootRoC_32 (K_ro : Nat) {Γ₁ Δ : List (Ty lSig)} (st : Var Γ₁ authStateTy) [Ext Γ₁ Δ]
    (rkE dhE : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {rkOut : (embedTy rtOutLTy).denote}
    (hrk : InGsuppL hw0 capG (rootRoC K_ro st rkE dhE) ρ rkOut) :
    rkOut.1.1.length ≤ 32 ∧ rkOut.1.2.length ≤ 32 :=
  (gsupp_rootRoC hw0 capG K_ro st rkE dhE ρ
    (L_rtKey := max L_rtKey (max ((mapExpr rkE).eval ρ).length ((mapExpr dhE).eval ρ).length))
    ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    (fun e he => ⟨(hst.root_ok e he).1.trans (Nat.le_max_left _ _),
      (hst.root_ok e he).2.1.trans (Nat.le_max_left _ _), (hst.root_ok e he).2.2⟩) hrk.mem).1

theorem dynX_findHonestC_le (S : Setup) (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {Lik L_ecPk : Nat}
    (zik : ewL hw0 capG ik ρ = 0) (hLik : ((mapExpr ik).eval ρ).length ≤ Lik)
    (hprin : ∀ p ∈ ((mapExpr (v st)).eval ρ).2.2.1, p.2.2.1.length ≤ L_ecPk) :
    dynX AG DS (trL hw0 (findHonestC S K st ik)) ρ ≤ findHonestCost w K Lik L_ecPk (capG (.inl .pow8)) := by
  unfold findHonestC findHonestCost letV findMV bindV; dsimp only [Comp.letC, Comp.findBoundedM]
  refine dynX_trL_letV_zero' hw0 capG ik _ ρ zik.le fun ikV hikV =>
    (dynX_trL_findM_fuel_le hw0 capG (min K S.N_dh) (stPrin (v st)) _ _ (m := 0) le_rfl
      (c := qBits1 w Lik (capG (.inl .pow8)) + (qBits1 w L_ecPk (capG (.inl .pow8)) + pbytesEqCost w 32 32 (capG (.inl .pow8) / 9)))
      fun e he => dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_pow8_le hw0 capG _ _ (me := 0) le_rfl (hikV ▸ hLik)) (by omega)
        fun p1 hp1 => dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_pow8_le hw0 capG _ _ (me := 0) le_rfl (hprin e (by simpa only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] using he))) (by omega)
          fun _ _ => (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (by shcr_ev (gsupp_q_pow8_len hw0 capG _ _ hp1))).trans (by pnat_omega)).trans
      (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ (Nat.min_le_left K S.N_dh))

private theorem gsupp_findHonestC_mem (S : Setup) (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {p}
    (hp : some p ∈ gsupp _ AG (wireEval (trL hw0 (findHonestC S K st ik)) ρ)) :
    p ∈ ((mapExpr (v st)).eval ρ).2.2.1 :=
  gsupp_trL_findM_some hw0 capG (min K S.N_dh) (stPrin (v st)) _ _ (mem_gsupp_trL_letV hw0 capG ik _ ρ hp)

private theorem dynX_findHonestHC_le (S : Setup) (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {Lik L_ecPk : Nat}
    (zik : ewL hw0 capG ik ρ = 0) (hLik : ((mapExpr ik).eval ρ).length ≤ Lik)
    (hprin : ∀ p ∈ ((mapExpr (v st)).eval ρ).2.2.1, p.2.2.1.length ≤ L_ecPk) :
    dynX AG DS (trL hw0 (findHonestHC S K st ik)) ρ ≤ findHonestHCost w K Lik L_ecPk (capG (.inl .pow8)) := by
  unfold findHonestHC findHonestHCost findMV bindV; dsimp only [Comp.findBoundedM]
  refine dynX_trL_bind_le_add hw0 capG _ _ ρ (dynX_q_pow8_le hw0 capG ik ρ zik.le hLik) (by omega) fun p1 hp1 =>
    (dynX_trL_findM_fuel_le hw0 capG (min K S.N_dh) (stPrin (v st)) _ _ (m := 0) le_rfl
      (c := qBits1 w L_ecPk (capG (.inl .pow8)) + pbytesEqCost w 32 32 (capG (.inl .pow8) / 9))
      fun e he => dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_pow8_le hw0 capG _ _ (me := 0) le_rfl (hprin e (by simpa only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] using he))) (by omega)
        fun _ _ => (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (by shcr_ev (gsupp_q_pow8_len hw0 capG ik ρ hp1))).trans (by pnat_omega)).trans
      (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ (Nat.min_le_left K S.N_dh))

private theorem gsupp_findHonestHC_mem (S : Setup) (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {p}
    (hp : some p ∈ gsupp _ AG (wireEval (trL hw0 (findHonestHC S K st ik)) ρ)) :
    p ∈ ((mapExpr (v st)).eval ρ).2.2.1 :=
  let ⟨_, _, hp2⟩ := mem_gsupp_trL_bind hw0 capG _ _ ρ hp
  gsupp_trL_findM_some hw0 capG (min K S.N_dh) (stPrin (v st)) _ _ hp2

private theorem dynX_isAdvRegC_le (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (pk : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {Lpk : Nat}
    (zpk : ewL hw0 capG pk ρ = 0) (hLpk : ((mapExpr pk).eval ρ).length ≤ Lpk) :
    dynX AG DS (trL hw0 (isAdvRegC K st pk)) ρ ≤ isAdvRegCost w K Lpk (capG (.inl .pow8)) := by
  unfold isAdvRegC isAdvRegCost bindV eAny
  exact dynX_trL_bind_le_add hw0 capG _ _ ρ (dynX_q_pow8_le hw0 capG pk ρ zpk.le hLpk) (by omega) fun _ hp =>
    (ewL_anyB_fuel_le hw0 capG K _ _ _ (ml := 0) le_rfl (C := pbytesEqCost w 32 32 (capG (.inl .pow8) / 9))
      fun _ _ => (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (by shcr_ev (gsupp_q_pow8_len hw0 capG pk ρ hp))).trans (by pnat_omega)).trans (by omega)

private theorem dynX_gameScan_unhoisted_le (S : Setup) (K : Nat) {Δ : List (Ty lSig)} {a : Ty lSig}
    (listE : Expr lOps (B 32 :: Δ) (.list a)) (keyE : Expr lOps (a :: B 32 :: Δ) (B 32))
    (pk : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {Lpk L_ecPk : Nat}
    (zpk : ewL hw0 capG pk ρ = 0) (hLpk : ((mapExpr pk).eval ρ).length ≤ Lpk)
    (zlist : ∀ pkV, ewL hw0 capG listE (envConsL pkV ρ) = 0)
    (zkey : ∀ pkV e, ewL hw0 capG keyE (envConsL e (envConsL pkV ρ)) = 0)
    (hlist : ∀ pkV e, e ∈ (mapExpr listE).eval (envConsL pkV ρ) → ((mapExpr keyE).eval (envConsL e (envConsL pkV ρ))).length ≤ L_ecPk) :
    dynX AG DS (trL hw0 (letV pk fun pkV => anyMV (min K S.N_dh) listE fun _ =>
      bindV (.queryPrim .pow8 keyE) fun p1 => bindV (.queryPrim .pow8 (v pkV)) fun p2 => .ret (.bytesBeq (v p1) (v p2)))) ρ ≤
      isGameSpkCost w K Lpk L_ecPk (capG (.inl .pow8)) := by
  unfold isGameSpkCost letV anyMV bindV; dsimp only [Comp.letC, Comp.anyBoundedM]
  refine dynX_trL_letV_zero' hw0 capG pk _ ρ zpk.le fun pkV hpkV =>
    (dynX_trL_anyM_fuel_le hw0 capG (min K S.N_dh) listE _ _ (m := 0) (zlist pkV).le
      (c := qBits1 w L_ecPk (capG (.inl .pow8)) + (qBits1 w Lpk (capG (.inl .pow8)) + pbytesEqCost w 32 32 (capG (.inl .pow8) / 9)))
      fun e he => dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_pow8_le hw0 capG keyE _ (me := 0) (zkey pkV e).le (hlist pkV e he)) (by omega)
        fun _ hp1 => dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_pow8_le hw0 capG _ _ (me := 0) le_rfl (hpkV ▸ hLpk)) (by omega)
          fun _ _ => (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (gsupp_q_pow8_len hw0 capG _ _ hp1)).trans (by pnat_omega)).trans
      (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ (Nat.min_le_left K S.N_dh))

private theorem dynX_gameScan_hoisted_le (S : Setup) (K : Nat) {Δ : List (Ty lSig)} {a : Ty lSig}
    (listE : Expr lOps (B 32 :: Δ) (.list a)) (keyE : Expr lOps (a :: B 32 :: Δ) (B 32))
    (pk : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {Lpk L_ecPk : Nat}
    (zpk : ewL hw0 capG pk ρ = 0) (hLpk : ((mapExpr pk).eval ρ).length ≤ Lpk)
    (zlist : ∀ p2, ewL hw0 capG listE (envConsL p2 ρ) = 0)
    (zkey : ∀ p2 e, ewL hw0 capG keyE (envConsL e (envConsL p2 ρ)) = 0)
    (hlist : ∀ p2 e, e ∈ (mapExpr listE).eval (envConsL p2 ρ) → ((mapExpr keyE).eval (envConsL e (envConsL p2 ρ))).length ≤ L_ecPk) :
    dynX AG DS (trL hw0 (bindV (.queryPrim .pow8 pk) fun p2 => anyMV (min K S.N_dh) listE fun _ =>
      bindV (.queryPrim .pow8 keyE) fun p1 => .ret (.bytesBeq (v p1) (v p2)))) ρ ≤
      isGameSpkHCost w K Lpk L_ecPk (capG (.inl .pow8)) := by
  unfold isGameSpkHCost anyMV bindV; dsimp only [Comp.anyBoundedM]
  exact dynX_trL_bind_le_add hw0 capG _ _ ρ (dynX_q_pow8_le hw0 capG pk ρ zpk.le hLpk) (by omega) fun p2 hp2 =>
    (dynX_trL_anyM_fuel_le hw0 capG (min K S.N_dh) listE _ _ (m := 0) (zlist p2).le
      (c := qBits1 w L_ecPk (capG (.inl .pow8)) + pbytesEqCost w 32 32 (capG (.inl .pow8) / 9))
      fun e he => dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_pow8_le hw0 capG keyE _ (me := 0) (zkey p2 e).le (hlist p2 e he)) (by omega)
        fun _ _ => (ewL_bytesBeq_right_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (by shcr_ev (gsupp_q_pow8_len hw0 capG pk ρ hp2))).trans (by pnat_omega)).trans
      (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ (Nat.min_le_left K S.N_dh))

private theorem dynX_koskBundleOk_gen (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ρ : Env (embedCtx Δ)) {L_qIk L_qSpk L_qOpk C1 C2 C3 : Nat}
    (cFind : Comp lOps lIface Δ (.opt (.prod .nat principalEntryTy)))
    (cSpk : Comp lOps lIface (.bool :: .opt (.prod .nat principalEntryTy) :: Δ) .bool)
    (cOpk : Comp lOps lIface (.prod .u32 (B 32) :: .bool :: .bool :: .bool :: .opt (.prod .nat principalEntryTy) :: Δ) .bool)
    (hIk : ((mapExpr (v bu)).eval ρ).1.length ≤ L_qIk) (hSpk : ((mapExpr (v bu)).eval ρ).2.2.1.length ≤ L_qSpk)
    (hOpk : ∀ o, ((mapExpr (v bu)).eval ρ).2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (h1 : dynX AG DS (trL hw0 cFind) ρ ≤ C1)
    (h2 : ∀ b1 p0, dynX AG DS (trL hw0 cSpk) (envConsL b1 (envConsL p0 ρ)) ≤ C2)
    (h3 : ∀ o, ((mapExpr (v bu)).eval ρ).2.2.2.2.1 = some o → ∀ b3 b2 b1 p0,
      dynX AG DS (trL hw0 cOpk) (envConsL o (envConsL b3 (envConsL b2 (envConsL b1 (envConsL p0 ρ))))) ≤ C3) :
    dynX AG DS (trL hw0 (bindV cFind fun p0 => bindV (isAdvRegC K st (buIkB (v bu))) fun b1 =>
        bindV cSpk fun b2 => bindV (isAdvRegC K st (buSpkB (v bu))) fun b3 =>
        caseOptV (buOpkB (v bu))
          (.ret (.boolAnd (.boolAnd (.boolOr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isSomeE (v p0)) (v b1))
            (.boolOr (v b2) (v b3))) (.litBool true))) fun o =>
        bindV cOpk fun b4 => bindV (isAdvRegC K st (.snd (v o))) fun b5 =>
          .ret (.boolAnd (.boolAnd (.boolOr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.isSomeE (v p0)) (v b1))
            (.boolOr (v b2) (v b3))) (.boolOr (v b4) (v b5))))) ρ ≤
      C1 + (isAdvRegCost w K L_qIk (capG (.inl .pow8)) + (C2 + (isAdvRegCost w K L_qSpk (capG (.inl .pow8)) +
        (C3 + isAdvRegCost w K L_qOpk (capG (.inl .pow8)))))) :=
  dynX_trL_bind_le hw0 capG _ _ ρ h1 fun p0 _ =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_isAdvRegC_le hw0 capG K st (buIkB (v bu)) _ rfl hIk) fun b1 _ =>
    dynX_trL_bind_le hw0 capG _ _ _ (h2 b1 p0) fun b2 _ =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_isAdvRegC_le hw0 capG K st (buSpkB (v bu)) _ rfl hSpk) fun b3 _ =>
    dynX_trL_caseOpt_zero hw0 capG (buOpkB (v bu)) _ _ _ (Nat.zero_le 0)
      (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _)) fun o ho =>
    dynX_trL_bind_le hw0 capG _ _ _ (h3 o ho b3 b2 b1 p0) fun _ _ =>
    dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_isAdvRegC_le hw0 capG K st (.snd (v .vz)) _ rfl (hOpk o ho))
      fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

theorem dynX_koskSenderOkC_le (S : Setup) (K : Nat) {Γ Δ : List (Ty lSig)} (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr lOps Δ (B 32)) (ρ : Env (embedCtx Δ)) {Lik L_ecPk : Nat}
    (zik : ewL hw0 capG ik ρ = 0) (hLik : ((mapExpr ik).eval ρ).length ≤ Lik)
    (hprin : ∀ p ∈ ((mapExpr (v st)).eval ρ).2.2.1, p.2.2.1.length ≤ L_ecPk) :
    dynX AG DS (trL hw0 (koskSenderOkC S K st ik)) ρ ≤ koskSenderOkCost w K Lik L_ecPk (capG (.inl .pow8)) := by
  unfold koskSenderOkC koskSenderOkCost letV bindV; dsimp only [Comp.letC]
  exact dynX_trL_letV_zero' hw0 capG ik _ ρ zik.le fun _ hikV =>
    dynX_trL_bind_le hw0 capG _ _ _ (dynX_findHonestC_le hw0 capG S K st _ _ rfl (hikV ▸ hLik) hprin) fun _ _ =>
      dynX_trL_bind_zero_tail hw0 capG _ _ _ (dynX_isAdvRegC_le hw0 capG K st _ _ rfl (hikV ▸ hLik))
        fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

section ResolveSig
attribute [local irreducible] findHonestC findHonestHC

private theorem dynX_resolveSigPk_gen {Δ : List (Ty lSig)} (ik : Expr lOps Δ (B 32))
    (cFind : Comp lOps lIface (B 32 :: Δ) (.opt (.prod .nat principalEntryTy))) (ρ : Env (embedCtx Δ))
    {C : Nat} (zik : ewL hw0 capG ik ρ = 0)
    (hFind : dynX AG DS (trL hw0 cFind) (envConsL ((mapExpr ik).eval ρ) ρ) ≤ C) :
    dynX AG DS (trL hw0 (letV ik fun ikV => bindV cFind fun fOpt =>
      .ret (eCaseOpt (v fOpt) (v ikV) fun p => _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.peIkSignPk (.snd (v p))))) ρ ≤ C :=
  dynX_trL_letV_zero hw0 capG ik _ ρ zik.le <|
    dynX_trL_bind_zero_tail hw0 capG _ _ _ hFind fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private theorem gsupp_resolveSigPk_gen {Δ : List (Ty lSig)} (ik : Expr lOps Δ (B 32))
    (cFind : Comp lOps lIface (B 32 :: Δ) (.opt (.prod .nat principalEntryTy))) (ρ : Env (embedCtx Δ))
    {Lik L_ecPk : Nat} (hLik : ((mapExpr ik).eval ρ).length ≤ Lik)
    (hFind : ∀ p, some p ∈ gsupp _ AG (wireEval (trL hw0 cFind) (envConsL ((mapExpr ik).eval ρ) ρ)) → p.2.2.2.2.1.length ≤ L_ecPk)
    {spk : Bytes} (hspk : InGsuppL hw0 capG (letV ik fun ikV => bindV cFind fun fOpt =>
      .ret (eCaseOpt (v fOpt) (v ikV) fun p => _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.peIkSignPk (.snd (v p)))) ρ spk) :
    spk.length ≤ max Lik L_ecPk := by
  obtain ⟨fOpt, hf, hret⟩ := mem_gsupp_trL_bind hw0 capG _ _ _ (mem_gsupp_trL_letV hw0 capG ik _ ρ hspk.mem)
  have hret' := mem_gsupp_trL_ret hw0 capG _ _ hret
  cases fOpt with
  | none => rw [hret']; exact hLik.trans (Nat.le_max_left _ _)
  | some p => rw [hret']; exact (hFind p hf).trans (Nat.le_max_right _ _)

private theorem dynX_checkSigs_gen {Γ₂ Δ : List (Ty lSig)} (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₂ Δ]
    (cRes : Comp lOps lIface Δ (B 32)) (ρ : Env (embedCtx Δ))
    {L_ecPk L_qIk L_qSpk L_qPqspk L_qSig C_res : Nat}
    (hSpk : ((mapExpr (v bu)).eval ρ).2.2.1.length ≤ L_qSpk) (hSpkSig : ((mapExpr (v bu)).eval ρ).2.2.2.1.length ≤ L_qSig)
    (hPqspk : ((mapExpr (v bu)).eval ρ).2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v bu)).eval ρ).2.2.2.2.2.2.2.length ≤ L_qSig)
    (hResDyn : dynX AG DS (trL hw0 cRes) ρ ≤ C_res)
    (hResSupp : ∀ spk ∈ gsupp _ AG (wireEval (trL hw0 cRes) ρ), spk.length ≤ max L_qIk L_ecPk) :
    dynX AG DS (trL hw0 (bindV cRes fun spk =>
        bindV (.queryPrim (.sigVerify 33) (.pair (v spk) (.pair (encEC (buSpkB (v bu)))
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buSpkSig (v bu))))) fun v1 =>
        bindV (.queryPrim (.sigVerify 1569) (.pair (v spk) (.pair (encKEM (buPqspkB (v bu)))
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.buPqspkSig (v bu))))) fun v2 => .ret (.boolAnd (v v1) (v v2)))) ρ ≤
      C_res + ((pbytesConsCost 32 L_qSpk + 6 + qBits3 w (max L_qIk L_ecPk) (L_qSpk + 1) L_qSig (capG (.inl (.sigVerify 1569)))) +
        (pbytesConsCost 1568 L_qPqspk + qBits3 w (max L_qIk L_ecPk) (L_qPqspk + 1) L_qSig (capG (.inl (.sigVerify 1569))))) := by
  refine dynX_trL_bind_le hw0 capG _ _ ρ hResDyn fun spk hspk =>
    dynX_trL_bind_le hw0 capG _ _ _ ?_ fun v1 _ =>
      dynX_trL_bind_zero_tail hw0 capG _ _ _ ?_ fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le
  · refine dynX_q_sigVerify33_le hw0 capG _ _ ?_ (hResSupp spk hspk) (eval_encEC_len_le (buSpkB (v bu)) _ hSpk) hSpkSig
    have := ewL_encEC_le hw0 capG (buSpkB (v bu)) (envConsL spk ρ) (Nat.zero_le 0) hSpk
    change 0 + (ewL hw0 capG (encEC (buSpkB (v bu))) _ + 0) ≤ pbytesConsCost 32 L_qSpk; omega
  · refine dynX_q_sigVerify1569_le hw0 capG _ _ ?_ (hResSupp spk hspk) (eval_encKEM_len_le (buPqspkB (v bu)) _ hPqspk) hPqspkSig
    have := ewL_encKEM_le hw0 capG (buPqspkB (v bu)) (envConsL v1 (envConsL spk ρ)) (Nat.zero_le 0) hPqspk
    change 0 + (ewL hw0 capG (encKEM (buPqspkB (v bu))) _ + 0) ≤ pbytesConsCost 1568 L_qPqspk; omega

theorem dynX_checkSigsC_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qPqspk L_qSig : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hIk : ((mapExpr (v bu)).eval ρ).1.length ≤ L_qIk) (hSpk : ((mapExpr (v bu)).eval ρ).2.2.1.length ≤ L_qSpk)
    (hSpkSig : ((mapExpr (v bu)).eval ρ).2.2.2.1.length ≤ L_qSig) (hPqspk : ((mapExpr (v bu)).eval ρ).2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v bu)).eval ρ).2.2.2.2.2.2.2.length ≤ L_qSig) :
    dynX AG DS (trL hw0 (checkSigsC S K st bu)) ρ ≤
      checkSigsCost w K L_qIk L_qSpk L_qPqspk L_qSig L_ecPk (capG (.inl .pow8)) (capG (.inl (.sigVerify 1569))) :=
  dynX_checkSigs_gen hw0 capG bu _ ρ hSpk hSpkSig hPqspk hPqspkSig
    (dynX_resolveSigPk_gen hw0 capG (buIkB (v bu)) _ ρ rfl (dynX_findHonestC_le hw0 capG S K st (v .vz) _ rfl hIk fun p hp => (hst.prin_ok p hp).2.1))
    (fun _ h => gsupp_resolveSigPk_gen hw0 capG (buIkB (v bu)) (findHonestC S K st (v .vz)) ρ hIk
      (fun p hf => (hst.prin_ok p (by simpa only [eval_mapExpr_v_step] using gsupp_findHonestC_mem hw0 capG S K st (v .vz) _ hf)).2.2.2) ⟨h⟩)

theorem dynX_checkSigsHC_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qPqspk L_qSig : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hIk : ((mapExpr (v bu)).eval ρ).1.length ≤ L_qIk) (hSpk : ((mapExpr (v bu)).eval ρ).2.2.1.length ≤ L_qSpk)
    (hSpkSig : ((mapExpr (v bu)).eval ρ).2.2.2.1.length ≤ L_qSig) (hPqspk : ((mapExpr (v bu)).eval ρ).2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v bu)).eval ρ).2.2.2.2.2.2.2.length ≤ L_qSig) :
    dynX AG DS (trL hw0 (checkSigsHC S K st bu)) ρ ≤
      checkSigsHCost w K L_qIk L_qSpk L_qPqspk L_qSig L_ecPk (capG (.inl .pow8)) (capG (.inl (.sigVerify 1569))) :=
  dynX_checkSigs_gen hw0 capG bu _ ρ hSpk hSpkSig hPqspk hPqspkSig
    (dynX_resolveSigPk_gen hw0 capG (buIkB (v bu)) _ ρ rfl (dynX_findHonestHC_le hw0 capG S K st (v .vz) _ rfl hIk fun p hp => (hst.prin_ok p hp).2.1))
    (fun _ h => gsupp_resolveSigPk_gen hw0 capG (buIkB (v bu)) (findHonestHC S K st (v .vz)) ρ hIk
      (fun p hf => (hst.prin_ok p (by simpa only [eval_mapExpr_v_step] using gsupp_findHonestHC_mem hw0 capG S K st (v .vz) _ hf)).2.2.2) ⟨h⟩)

end ResolveSig

private abbrev preCheckBody (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (cFind : Comp lOps lIface (.prod .nat principalEntryTy :: sessionIdTy :: B authMaxMsgLen :: B authMaxMsgLen :: preKeyBundleTy :: Δ) (.opt (.prod .nat principalEntryTy)))
    (cKosk : Comp lOps lIface (.bool :: .opt (.prod .nat principalEntryTy) :: .prod .nat principalEntryTy :: sessionIdTy :: B authMaxMsgLen :: B authMaxMsgLen :: preKeyBundleTy :: Δ) .bool) :
    Comp lOps lIface Δ (.opt pauseTy) :=
  letV (.fst (.snd (.snd (v x)))) fun bu => letV (.fst (.snd (.snd (.snd (v x))))) fun m0 =>
  letV (.snd (.snd (.snd (.snd (v x))))) fun m1 =>
  letV (if opk then (.inl (.pair (.fst (v x)) (.fst (.snd (v x)))) : Expr lOps _ sessionIdTy)
    else .inr (.inl (.pair (.fst (v x)) (.fst (.snd (v x)))))) fun sid =>
  .iteC (.boolNot (natEq (.bytesLen (v m0)) (.bytesLen (v m1)))) (.ret .noneE) <|
  .iteC (eAny K (stUsedS (v st)) fun e => _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sidEq (v e) (v sid)) (.ret .noneE) <|
  caseOptV (eFind K (stPrin (v st)) fun e => natEq (.fst (v e)) (.fst (v x))) (.ret .noneE) fun uE =>
  bindV cFind fun pp =>
  letV (eCaseOpt (v pp) (.litBool false) fun p => .boolNot (peCorrupted (.snd (v p)))) fun fresh =>
  .iteC (.boolAnd (.boolNot (v fresh)) (.boolNot (.bytesBeq (v m0) (v m1)))) (.ret .noneE) <|
  bindV cKosk fun ok => .iteC (.boolNot (v ok)) (.ret .noneE)
    (.ret (.someE (.pair (v sid) (.pair (v bu) (.pair (.pair (v m0) (v m1))
      (.pair (.snd (v uE)) (.pair (v pp)
        (.ite (v fresh) (.ite (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSecb (v st)) (v m1) (v m0)) (v m0)))))))))

private theorem dynX_preCheck_gen (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_qIk L_qSpk L_qOpk L_pt C_find C_kosk : Nat}
    (cFind : Comp lOps lIface (.prod .nat principalEntryTy :: sessionIdTy :: B authMaxMsgLen :: B authMaxMsgLen :: preKeyBundleTy :: Δ) (.opt (.prod .nat principalEntryTy)))
    (cKosk : Comp lOps lIface (.bool :: .opt (.prod .nat principalEntryTy) :: .prod .nat principalEntryTy :: sessionIdTy :: B authMaxMsgLen :: B authMaxMsgLen :: preKeyBundleTy :: Δ) .bool)
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk) (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt)
    (hFind : ∀ uE sidV m1V m0V buV, buV.1.length ≤ L_qIk →
      dynX AG DS (trL hw0 cFind) (envConsL uE (envConsL sidV (envConsL m1V (envConsL m0V (envConsL buV ρ))))) ≤ C_find)
    (hKosk : ∀ freshV pp uE sidV m1V m0V buV, buV.1.length ≤ L_qIk → buV.2.2.1.length ≤ L_qSpk →
      (∀ o, buV.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk) →
      dynX AG DS (trL hw0 cKosk) (envConsL freshV (envConsL pp (envConsL uE (envConsL sidV (envConsL m1V (envConsL m0V (envConsL buV ρ))))))) ≤ C_kosk) :
    dynX AG DS (trL hw0 (preCheckBody K opk st x cFind cKosk)) ρ ≤
      2 * pbytesLenCost + (C_find + (pbytesEqCost w 4096 4096 L_pt + C_kosk)) := by
  unfold preCheckBody letV caseOptV bindV eAny eFind; dsimp only [Comp.letC, Comp.iteC]
  refine dynX_trL_letV_zero' hw0 capG _ _ ρ le_rfl fun buV hbuV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun m0V hm0V =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun m1V _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ (by cases opk <;> exact (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le) fun sidV _ => ?_
  simp only [eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at hbuV hm0V
  exact dynX_trL_ite_le hw0 capG _ _ _ _ le_rfl (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_ite_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_caseOpt_zero hw0 capG _ _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le (fun _ => Nat.zero_le _) fun uE _ =>
    dynX_trL_bind_le hw0 capG _ _ _ (hFind uE sidV m1V m0V buV (hbuV ▸ hIk)) fun pp _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le fun freshV _ =>
    dynX_trL_ite_le hw0 capG _ _ _ _
      (by simp only [ewL_and, ewL_not]
          exact (Nat.add_le_add (le_rfl : 0 ≤ 0) (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (hm0V ▸ hM0))).trans (by pnat_omega))
      (fun _ => Nat.zero_le _) fun _ =>
    dynX_trL_bind_zero_tail hw0 capG _ _ _ (hKosk freshV pp uE sidV m1V m0V buV (hbuV ▸ hIk) (hbuV ▸ hSpk) (hbuV ▸ hOpk))
      fun _ _ => dynX_trL_ite_zero hw0 capG _ _ _ _ le_rfl (fun _ => Nat.zero_le _) fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

private theorem gsupp_preCheck_gen (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (cFind : Comp lOps lIface (.prod .nat principalEntryTy :: sessionIdTy :: B authMaxMsgLen :: B authMaxMsgLen :: preKeyBundleTy :: Δ) (.opt (.prod .nat principalEntryTy)))
    (cKosk : Comp lOps lIface (.bool :: .opt (.prod .nat principalEntryTy) :: .prod .nat principalEntryTy :: sessionIdTy :: B authMaxMsgLen :: B authMaxMsgLen :: preKeyBundleTy :: Δ) .bool)
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hq : SendQKeyBounds L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v x)).eval ρ))
    {d : pauseValTy} (hd : InGsuppL hw0 capG (preCheckBody K opk st x cFind cKosk) ρ (some d)) :
    ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt d := by
  unfold preCheckBody letV caseOptV bindV at hd; dsimp only [Comp.letC, Comp.iteC] at hd
  obtain ⟨buV, hbuV, hd⟩ := inGsuppL_letV' hw0 capG _ _ ρ hd
  obtain ⟨m0V, hm0V, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
  obtain ⟨m1V, hm1V, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
  obtain ⟨sidV, _, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
  simp only [eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at hbuV hm0V hm1V
  rcases inGsuppL_ite hw0 capG _ _ _ _ hd with ⟨_, h⟩ | ⟨_, hd⟩; · exact False.elim (inGsuppL_ret_none hw0 capG _ h)
  rcases inGsuppL_ite hw0 capG _ _ _ _ hd with ⟨_, h⟩ | ⟨_, hd⟩; · exact False.elim (inGsuppL_ret_none hw0 capG _ h)
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hd with ⟨_, h⟩ | ⟨uE, huE, hd⟩; · exact False.elim (inGsuppL_ret_none hw0 capG _ h)
  have huEmem := mapExpr_eFind_mem _ _ _ _ huE
  simp only [stPrin, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at huEmem
  have huEok := hst.prin_ok uE huEmem
  obtain ⟨_, _, hd⟩ := inGsuppL_bind hw0 capG _ _ _ hd
  obtain ⟨_, _, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
  rcases inGsuppL_ite hw0 capG _ _ _ _ hd with ⟨_, h⟩ | ⟨_, hd⟩; · exact False.elim (inGsuppL_ret_none hw0 capG _ h)
  obtain ⟨_, _, hd⟩ := inGsuppL_bind hw0 capG _ _ _ hd
  rcases inGsuppL_ite hw0 capG _ _ _ _ hd with ⟨_, h⟩ | ⟨_, hd⟩; · exact False.elim (inGsuppL_ret_none hw0 capG _ h)
  have hret := inGsuppL_ret_some hw0 capG _ _ hd
  simp only [eval_mapExpr_pair, eval_mapExpr_snd, eval_mapExpr_ite, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hret
  rw [hret]
  exact ⟨hbuV ▸ hq.ik, hbuV ▸ hq.spk, hbuV ▸ hq.spkSig, hbuV ▸ hq.opk, hbuV ▸ hq.pqspk, hbuV ▸ hq.pqspkSig,
    hm0V ▸ hq.m0, hm1V ▸ hq.m1, huEok.1, huEok.2.1, ite_ite_len_le (hm0V ▸ hq.m0) (hm1V ▸ hq.m1)⟩

theorem dynX_preCheckC_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_pt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk) (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt) :
    dynX AG DS (trL hw0 (preCheckC S K opk st x)) ρ ≤ preCheckCost w K L_qIk L_qSpk L_qOpk L_pt L_ecPk (capG (.inl .pow8)) := by
  unfold preCheckC preCheckCost
  exact dynX_preCheck_gen hw0 capG K opk st x ρ _ _ hIk hSpk hOpk hM0
    (fun _ _ _ _ _ hbuIk => dynX_findHonestC_le hw0 capG S K st _ _ rfl hbuIk fun p hp => (hst.prin_ok p (by shcr_ev hp)).2.1)
    (fun _ _ _ _ _ _ _ hbuIk hbuSpk hbuOpk => dynX_koskBundleOk_gen hw0 capG K st _ _ _ _ _
      (by shcr_ev hbuIk) (by shcr_ev hbuSpk) (by shcr_ev hbuOpk)
      (dynX_findHonestC_le hw0 capG S K st _ _ rfl (by shcr_ev hbuIk) fun p hp => (hst.prin_ok p (by shcr_ev hp)).2.1)
      (fun _ _ => dynX_gameScan_unhoisted_le hw0 capG S K (stSpks (v st)) (sbSpkPk (.snd (v .vz))) _ _ rfl (by shcr_ev hbuSpk)
        (fun _ => rfl) (fun _ _ => rfl) fun _ b hb => (hst.spks_ok b (by shcr_ev hb)).2.1)
      (fun o ho _ _ _ _ => dynX_gameScan_unhoisted_le hw0 capG S K (stOpks (v st))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.oeOpkPk (.snd (v .vz))) _ _ rfl (hbuOpk o (by shcr_ev ho))
        (fun _ => rfl) (fun _ _ => rfl) fun _ o' ho' => (hst.opks_ok o' (by shcr_ev ho')).2))

theorem gsupp_preCheckC_some (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk) (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hSpkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.1.length ≤ L_qSig)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hPqspk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt) (hM1 : ((mapExpr (v x)).eval ρ).2.2.2.2.length ≤ L_pt)
    {d : pauseValTy} (hd0 : some d ∈ gsupp _ AG (wireEval (trL hw0 (preCheckC S K opk st x)) ρ)) :
    ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt d :=
  gsupp_preCheck_gen hw0 capG K opk st x ρ _ _ hst ⟨hIk, hSpk, hSpkSig, hOpk, hPqspk, hPqspkSig, hM0, hM1⟩ ⟨hd0⟩

theorem dynX_preCheckHC_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_pt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk) (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt) :
    dynX AG DS (trL hw0 (preCheckHC S K opk st x)) ρ ≤ preCheckHCost w K L_qIk L_qSpk L_qOpk L_pt L_ecPk (capG (.inl .pow8)) := by
  unfold preCheckHC preCheckHCost
  exact dynX_preCheck_gen hw0 capG K opk st x ρ _ _ hIk hSpk hOpk hM0
    (fun _ _ _ _ _ hbuIk => dynX_findHonestHC_le hw0 capG S K st _ _ rfl hbuIk fun p hp => (hst.prin_ok p (by shcr_ev hp)).2.1)
    (fun _ _ _ _ _ _ _ hbuIk hbuSpk hbuOpk => dynX_koskBundleOk_gen hw0 capG K st _ _ _ _ _
      (by shcr_ev hbuIk) (by shcr_ev hbuSpk) (by shcr_ev hbuOpk)
      (dynX_findHonestHC_le hw0 capG S K st _ _ rfl (by shcr_ev hbuIk) fun p hp => (hst.prin_ok p (by shcr_ev hp)).2.1)
      (fun _ _ => dynX_gameScan_hoisted_le hw0 capG S K (stSpks (v st)) (sbSpkPk (.snd (v .vz))) _ _ rfl (by shcr_ev hbuSpk)
        (fun _ => rfl) (fun _ _ => rfl) fun _ b hb => (hst.spks_ok b (by shcr_ev hb)).2.1)
      (fun o ho _ _ _ _ => dynX_gameScan_hoisted_le hw0 capG S K (stOpks (v st))
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.oeOpkPk (.snd (v .vz))) _ _ rfl (hbuOpk o (by shcr_ev ho))
        (fun _ => rfl) (fun _ _ => rfl) fun _ o' ho' => (hst.opks_ok o' (by shcr_ev ho')).2))

theorem gsupp_preCheckHC_some (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk) (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hSpkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.1.length ≤ L_qSig)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hPqspk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt) (hM1 : ((mapExpr (v x)).eval ρ).2.2.2.2.length ≤ L_pt)
    {d : pauseValTy} (hd0 : some d ∈ gsupp _ AG (wireEval (trL hw0 (preCheckHC S K opk st x)) ρ)) :
    ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt d :=
  gsupp_preCheck_gen hw0 capG K opk st x ρ _ _ hst ⟨hIk, hSpk, hSpkSig, hOpk, hPqspk, hPqspkSig, hM0, hM1⟩ ⟨hd0⟩

section TryPause
attribute [local irreducible] preCheckC checkSigsC

theorem dynX_tryPauseC_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v s)).eval ρ).1)
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk) (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hSpkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.1.length ≤ L_qSig)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hPqspk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt) (hM1 : ((mapExpr (v x)).eval ρ).2.2.2.2.length ≤ L_pt) :
    dynX AG DS (trL hw0 (tryPauseC S K opk s x)) ρ ≤
      tryPauseCost w K L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_ecPk (capG (.inl .pow8)) (capG (.inl (.sigVerify 1569))) := by
  have hq0 : SendQKeyBounds L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v x)).eval ρ) :=
    ⟨hIk, hSpk, hSpkSig, hOpk, hPqspk, hPqspkSig, hM0, hM1⟩
  unfold tryPauseC tryPauseCost
  refine dynX_trL_ite_zero hw0 capG _ _ _ ρ (ewL_sendGuardE_eq_zero hw0 capG opk (v x) rfl ρ).le (fun _ => Nat.zero_le _) fun _ => ?_
  unfold letV caseOptV bindV; dsimp only [Comp.letC, Comp.caseOptC]
  refine dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun stV hstV => ?_
  simp only [scBase, eval_mapExpr_fst] at hstV
  have hstVB : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey stV := hstV ▸ hst
  have hst1 : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v (.vz : Var (authStateTy :: Δ) authStateTy))).eval (envConsL stV ρ)) := by shcr_ev hstVB
  have hq1 : SendQKeyBounds L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v x : Expr lOps (authStateTy :: Δ) sendQTy)).eval (envConsL stV ρ)) := by shcr_ev hq0
  refine dynX_trL_bind_le hw0 capG (preCheckC S K opk (.vz : Var (authStateTy :: Δ) authStateTy) x) _ (envConsL stV ρ)
    (dynX_preCheckC_le hw0 capG S K opk _ x (envConsL stV ρ) hst1 hq1.ik hq1.spk hq1.opk hq1.m0) fun pc hpc0 =>
    dynX_trL_caseOpt_zero hw0 capG _ _ _ _ le_rfl (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _)) fun d hdEq => ?_
  simp only [eval_mapExpr_v_vz] at hdEq
  have hdB := gsupp_preCheckC_some hw0 capG S K opk (Δ := authStateTy :: Δ) _ x (envConsL stV ρ)
    hst1 hq1.ik hq1.spk hq1.spkSig hq1.opk hq1.pqspk hq1.pqspkSig hq1.m0 hq1.m1 (hdEq ▸ hpc0)
  refine dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun buV hbuV => ?_
  simp only [pdBu, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_vz] at hbuV; subst hbuV
  exact dynX_trL_bind_zero_tail hw0 capG _ _ _
    (dynX_checkSigsC_le hw0 capG S K _ _ _ (by shcr_ev hstVB) (by shcr_ev hdB.bu_ik)
      (by shcr_ev hdB.bu_spk) (by shcr_ev hdB.bu_spkSig) (by shcr_ev hdB.bu_pqspk) (by shcr_ev hdB.bu_pqspkSig))
    fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le

theorem gsupp_tryPauseC_some (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v s)).eval ρ).1)
    (hIk : ((mapExpr (v x)).eval ρ).2.2.1.1.length ≤ L_qIk) (hSpk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.1.length ≤ L_qSpk)
    (hSpkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.1.length ≤ L_qSig)
    (hOpk : ∀ o, ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk)
    (hPqspk : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.1.length ≤ L_qPqspk)
    (hPqspkSig : ((mapExpr (v x)).eval ρ).2.2.1.2.2.2.2.2.2.2.length ≤ L_qSig)
    (hM0 : ((mapExpr (v x)).eval ρ).2.2.2.1.length ≤ L_pt) (hM1 : ((mapExpr (v x)).eval ρ).2.2.2.2.length ≤ L_pt)
    {d : pauseValTy} (hd0 : some d ∈ gsupp _ AG (wireEval (trL hw0 (tryPauseC S K opk s x)) ρ)) :
    ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt d := by
  have hq0 : SendQKeyBounds L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v x)).eval ρ) :=
    ⟨hIk, hSpk, hSpkSig, hOpk, hPqspk, hPqspkSig, hM0, hM1⟩
  have hd : InGsuppL hw0 capG (tryPauseC S K opk s x) ρ (some d) := ⟨hd0⟩
  unfold tryPauseC letV bindV caseOptV at hd
  dsimp only [Comp.iteC, Comp.letC, Comp.caseOptC, Expr.noneE, Expr.someE, Expr.boolNot] at hd
  rcases inGsuppL_ite hw0 capG _ _ _ ρ hd with ⟨_, h⟩ | ⟨_, hd⟩; · exact False.elim (inGsuppL_ret_none hw0 capG _ h)
  obtain ⟨stV, hstV, hd⟩ := inGsuppL_letV' hw0 capG _ _ ρ hd
  simp only [scBase, eval_mapExpr_fst] at hstV
  have hst1 : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v (.vz : Var (authStateTy :: Δ) authStateTy))).eval (envConsL stV ρ)) := by
    simp only [eval_mapExpr_v_vz, hstV]; exact hst
  have hq1 : SendQKeyBounds L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v x : Expr lOps (authStateTy :: Δ) sendQTy)).eval (envConsL stV ρ)) := by shcr_ev hq0
  obtain ⟨pc, hpc, hd⟩ := inGsuppL_bind hw0 capG _ _ (envConsL stV ρ) hd
  rcases inGsuppL_caseOpt hw0 capG _ _ _ _ hd with ⟨_, h⟩ | ⟨d0, hd0Eq, hd⟩; · exact False.elim (inGsuppL_ret_none hw0 capG _ h)
  simp only [eval_mapExpr_v_vz] at hd0Eq
  obtain ⟨_, _, hd⟩ := inGsuppL_letV' hw0 capG _ _ _ hd
  obtain ⟨_, _, hd⟩ := inGsuppL_bind hw0 capG _ _ _ hd
  have hret := inGsuppL_ret hw0 capG _ _ hd
  simp only [eval_mapExpr_ite, eval_mapExpr_some, eval_mapExpr_none] at hret
  split_ifs at hret
  have hdEq : d = d0 := by simpa only [eval_mapExpr_v_step, eval_mapExpr_v_vz] using Option.some.inj hret
  subst hdEq
  exact gsupp_preCheckC_some hw0 capG S K opk (Δ := authStateTy :: Δ) _ x (envConsL stV ρ)
    hst1 hq1.ik hq1.spk hq1.spkSig hq1.opk hq1.pqspk hq1.pqspkSig hq1.m0 hq1.m1 (hd0Eq ▸ hpc.mem)

end TryPause

section FinishSend
attribute [local irreducible] hkdfOrRoC rootRoC

theorem dynX_shcrFinishSendKC_le (K_on K_ro : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32)))) (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt L_ss : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hd : ShcrPauseKeyBounds L_ecPk L_qIk L_qSpk L_qOpk L_qPqspk L_qSig L_pt ((mapExpr (v d)).eval ρ))
    (hks1 : ((mapExpr (v ks)).eval ρ).1.length ≤ 32) (hks2 : ((mapExpr (v ks)).eval ρ).2.1.length ≤ 32)
    (hks3 : ((mapExpr (v ks)).eval ρ).2.2.length ≤ 32) (hsc1 : ((mapExpr (v sc)).eval ρ).1.length ≤ L_ss)
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + L_ss ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) :
    dynX AG DS (trL hw0 (shcrFinishSendKC K_on K_ro st d ks sc)) ρ ≤
      shcrFinishSendCost w K_on K_ro L_ecPk L_kemPk L_qIk L_qSpk L_qOpk L_ss L_pt capG := by
  have _ := And.intro hRoFit hRtFit
  unfold shcrFinishSendKC shcrFinishSendCost letV caseOptV bindV; dsimp only [Comp.letC]
  refine dynX_trL_letV_zero' hw0 capG _ _ ρ le_rfl fun _ _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun buV hbuV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun m0V hm0V =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun uEV huEV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun _ _ =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun ptV hptV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun ekSkV hekSkV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun ephSkV hephSkV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ le_rfl fun spqrCoinsV hspqrCoinsV =>
    dynX_trL_letV_zero' hw0 capG _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le fun _ _ => ?_
  simp only [pdBu, pdM0, pdUI, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step]
    at hbuV hm0V huEV hptV hekSkV hephSkV hspqrCoinsV
  have hbuIk : buV.1.length ≤ L_qIk := hbuV ▸ hd.bu_ik
  have hbuSpk : buV.2.2.1.length ≤ L_qSpk := hbuV ▸ hd.bu_spk
  have hbuOpk : ∀ o, buV.2.2.2.2.1 = some o → o.2.length ≤ L_qOpk := hbuV ▸ hd.bu_opk
  have hm0L : m0V.length ≤ L_pt := hm0V ▸ hd.m0_ok
  have huESk : uEV.1.length ≤ 32 := huEV ▸ hd.ue_sk
  have huEPk : uEV.2.1.length ≤ L_ecPk := huEV ▸ hd.ue_pk
  have hptL : ptV.length ≤ L_pt := hptV ▸ hd.pt_ok
  have hekSkL : ekSkV.length ≤ 32 := hekSkV ▸ hks1
  have hephSkL : ephSkV.length ≤ 32 := hephSkV ▸ hks2
  have hspqrL : spqrCoinsV.length ≤ 32 := hspqrCoinsV ▸ hks3
  refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519Base_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hekSkL)) (Nat.zero_add _).le fun _ _ =>
    dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_evf peSecIKA0, huESk) (by shcr_evf buSpkB, hbuSpk)) (Nat.zero_add _).le fun _ hdh1 =>
    dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hekSkL) (by shcr_evf buIkB, hbuIk)) (Nat.zero_add _).le fun _ hdh2 =>
    dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hekSkL) (by shcr_evf buSpkB, hbuSpk)) (Nat.zero_add _).le fun _ hdh3 =>
    dynX_trL_bind_le hw0 capG _ _ _ ?_ fun _ hdh4 => ?_
  · refine dynX_q_x25519_le hw0 capG _ _ ?_ (by shcr_ev hekSkL) ?_
    · change 0 + ewL hw0 capG (getDBytes _) _ ≤ pbytesLitCost 32 0
      exact (Nat.add_le_add_left (ewL_getDBytes_le hw0 capG _ _ (mo := 0) (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le) 0).trans (by pnat_omega)
    · simp only [eval_mapExpr_pair]; refine eval_getDBytes_len_le _ _ fun b hb => ?_
      simp only [optSnd, buOpkB, eval_mapExpr_eCaseOpt, eval_mapExpr_some, eval_mapExpr_none,
        eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hb
      cases hop : buV.2.2.2.2.1 with
      | none => rw [hop] at hb; cases hb
      | some o => rw [hop] at hb; cases Option.some.inj hb; exact hbuOpk o hop
  · have hdh1L := gsupp_q_x25519_len hw0 capG _ _ hdh1; have hdh2L := gsupp_q_x25519_len hw0 capG _ _ hdh2
    have hdh3L := gsupp_q_x25519_len hw0 capG _ _ hdh3; have hdh4L := gsupp_q_x25519_len hw0 capG _ _ hdh4
    refine dynX_trL_bind_le hw0 capG _ _ _
      (dynX_hkdfOrRoC_true_le hw0 capG K_ro st _ _
        (msec := buildSecretsCost (capG (.inl .x25519) / 9) (capG (.inl .x25519) / 9) (capG (.inl .x25519) / 9) (capG (.inl .x25519) / 9) L_ss)
        ((ewL_buildSecretsE_le hw0 capG _ _ _ _ _ _
          (L1 := capG (.inl .x25519) / 9) (L2 := capG (.inl .x25519) / 9) (L3 := capG (.inl .x25519) / 9) (L4 := capG (.inl .x25519) / 9) (Lss := L_ss)
          rfl rfl rfl (mdh4 := 0) (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le rfl
          (by shcr_ev hdh1L) (by shcr_ev hdh2L) (by shcr_ev hdh3L)
          (fun b hb => by
            simp only [buOpkB, eval_mapExpr_eCaseOpt, eval_mapExpr_some, eval_mapExpr_none,
              eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hb
            cases hop : buV.2.2.2.2.1 <;> rw [hop] at hb <;> [cases hb; exact Option.some.inj hb ▸ hdh4L])
          (by shcr_ev hsc1)).trans (by pnat_omega))
        (eval_buildSecretsE_len_le _ _ _ _ _ _
          (L1 := capG (.inl .x25519) / 9) (L2 := capG (.inl .x25519) / 9) (L3 := capG (.inl .x25519) / 9) (L4 := capG (.inl .x25519) / 9) (Lss := L_ss)
          (by shcr_ev hdh1L) (by shcr_ev hdh2L) (by shcr_ev hdh3L)
          (fun b hb => by
            simp only [buOpkB, eval_mapExpr_eCaseOpt, eval_mapExpr_some, eval_mapExpr_none,
              eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hb
            cases hop : buV.2.2.2.2.1 <;> rw [hop] at hb <;> [cases hb; exact Option.some.inj hb ▸ hdh4L])
          (by shcr_ev hsc1)))
      fun dr hdr => ?_
    have hdrL := gsupp_hkdfOrRoC_true_32 hw0 capG K_ro st _ _ (by shcr_ev hst) ⟨hdr⟩
    refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519Base_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hephSkL)) (Nat.zero_add _).le fun _ hephPk =>
      dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_x25519_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hephSkL) (by shcr_evf buSpkB, hbuSpk)) (Nat.zero_add _).le fun _ hdhR =>
      dynX_trL_bind_le hw0 capG _ _ _ (dynX_rootRoC_le hw0 capG K_ro st _ _ _ rfl rfl (by shcr_ev hdrL.1) (by shcr_ev (gsupp_q_x25519_len hw0 capG _ _ hdhR))) fun _ hrkOut => ?_
    have hephPkL := gsupp_q_x25519Base_len hw0 capG _ _ hephPk
    have hrkOutL := gsupp_rootRoC_32 hw0 capG K_ro st _ _ _ (by shcr_ev hst) ⟨hrkOut⟩
    refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_chainKdfSeed_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hrkOutL.2)) (Nat.zero_add _).le fun _ hmkSeed =>
      dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_chainKdfNext_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hrkOutL.2)) (Nat.zero_add _).le fun _ _ =>
      dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_spqrInitSend_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev hdrL.2.2) (by shcr_ev hspqrL)) (Nat.zero_add _).le fun sp? hsp? =>
      dynX_trL_caseOpt_zero hw0 capG (v .vz) _ _ _ le_rfl (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le.trans (Nat.zero_le _)) fun sp hspEq => ?_
    simp only [eval_mapExpr_v_vz] at hspEq; subst hspEq
    have hspL := gsupp_q_spqrInitSend_len hw0 capG _ _ hsp?
    refine dynX_trL_bind_le_add hw0 capG _ _ _ (dynX_q_deriveMsgKeys_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev (gsupp_q_chainKdfSeed_len hw0 capG _ _ hmkSeed)) (by shcr_ev hspL.1)) (Nat.zero_add _).le fun _ hmk =>
      dynX_trL_letV_le' hw0 capG _ _ _ (ewL_firstMsgADE_le hw0 capG _ _ _ _ _ rfl rfl rfl rfl (by shcr_evf peIkAPk, huEPk) (by shcr_evf buIkB, hbuIk) (by shcr_ev hephPkL) (by shcr_ev hspL.2)) fun adV hadV =>
      dynX_trL_bind_le_add hw0 capG _ _ _
        (dynX_q_aeadEnc_le hw0 capG _ _ (me := 0) le_rfl (by shcr_ev (gsupp_q_deriveMsgKeys_len hw0 capG _ _ hmk))
          (by shcr_ev (hadV ▸ eval_firstMsgADE_len_le _ _ _ _ _ (by shcr_evf peIkAPk, huEPk) (by shcr_evf buIkB, hbuIk) (by shcr_ev hephPkL) (by shcr_ev hspL.2))) (by shcr_ev hptL))
        (by omega) fun _ _ =>
      dynX_trL_letV_zero' hw0 capG _ _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le fun _ _ =>
      dynX_trL_letV_le' hw0 capG _ _ _ ?_ fun _ _ =>
      (dynX_trL_letV_le' hw0 capG _ _ _ (m := pbytesEqCost w 4096 4096 L_pt) (n := 0) ?_
        fun _ _ => dynX_trL_ret_le hw0 capG _ _ (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le).trans (by omega)
    · unfold eCaseOpt eAny Expr.boolAnd natEq
      refine ewL_caseOpt_zero hw0 capG _ _ _ _ le_rfl (fun _ => Nat.zero_le _) fun _ _ =>
        Nat.add_le_add
          ((ewL_anyB_fuel_le hw0 capG K_on _ _ _ (ml := 0) le_rfl (C := pbytesEqCost w 32 32 L_ecPk) fun b hb => by
            simp only [stSpks, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at hb
            change (0 + 0) + ewL hw0 capG (.bytesBeq _ _) _ ≤ _
            exact (Nat.add_le_add le_rfl (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (by shcr_evf sbSpkPk, (hst.spks_ok b hb).2.1))).trans (by pnat_omega)).trans (by omega))
          ((ewL_anyB_fuel_le hw0 capG K_on _ _ _ (ml := 0) le_rfl (C := pbytesEqCost w 1568 1568 L_kemPk) fun b hb => by
            simp only [stSpks, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at hb
            change (0 + 0) + ewL hw0 capG (.bytesBeq _ _) _ ≤ _
            exact (Nat.add_le_add le_rfl (ewL_bytesBeq_left_le hw0 capG _ _ _ (ma := 0) (mb := 0) le_rfl le_rfl (by shcr_evf sbPqspkPk, (hst.spks_ok b hb).2.2.2))).trans (by pnat_omega)).trans (by omega))
    · simp only [seMk, buIkB, buSpkB, buOpkB, buPqspkB, Expr.boolAnd, Expr.boolNot, ewL_pair,
        ewL_fst, ewL_snd, ewL_and, ewL_not, ewL_v, ewL_bool, ewL_optSnd_eq, Nat.zero_add]
      exact (ewL_bytesBeq_left_le hw0 capG (m := authMaxMsgLen) (n := authMaxMsgLen) _ _ _ (ma := 0) (mb := 0) (L := L_pt) le_rfl le_rfl (by shcr_ev hm0L)).trans (by pnat_omega)

private theorem step_letV {Γ : List (Ty lSig)} {a b : Ty lSig} {e : Expr lOps Γ a}
    {k : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote}
    (h : InGsuppL hw0 capG (letV e k) ρ out) : ∃ x, x = (mapExpr e).eval ρ ∧ InGsuppL hw0 capG (k .vz) (envConsL x ρ) out :=
  inGsuppL_letV' hw0 capG e (k .vz) ρ h

private theorem step_bindV {Γ : List (Ty lSig)} {a b : Ty lSig} {c : Comp lOps lIface Γ a}
    {k : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b} {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote}
    (h : InGsuppL hw0 capG (bindV c k) ρ out) : ∃ x, InGsuppL hw0 capG c ρ x ∧ InGsuppL hw0 capG (k .vz) (envConsL x ρ) out :=
  inGsuppL_bind hw0 capG c (k .vz) ρ h

private theorem step_caseOptV {Γ : List (Ty lSig)} {a b : Ty lSig} {e : Expr lOps Γ (.opt a)}
    {kn : Comp lOps lIface Γ b} {ks : Var (a :: Γ) a → Comp lOps lIface (a :: Γ) b}
    {ρ : Env (embedCtx Γ)} {out : (embedTy b).denote} (h : InGsuppL hw0 capG (caseOptV e kn ks) ρ out) :
    ((mapExpr e).eval ρ = none ∧ InGsuppL hw0 capG kn ρ out) ∨
    ∃ v, (mapExpr e).eval ρ = some v ∧ InGsuppL hw0 capG (ks .vz) (envConsL v ρ) out :=
  inGsuppL_caseOpt hw0 capG e kn (ks .vz) ρ h

private theorem gsupp_shcrFinishSendKC_core (K_on K_ro : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32)))) (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy FinTy).denote} (hout0 : InGsuppL hw0 capG (shcrFinishSendKC K_on K_ro st d ks sc) ρ out) :
    ShcrFinishSendRespSpec capG ((mapExpr (v d)).eval ρ).2.2.2.1.2.1 ((mapExpr (v sc)).eval ρ).2 out.1 ∧
    (∀ L_ss, ((mapExpr (v sc)).eval ρ).1.length ≤ L_ss →
      32 + 4 * (capG (.inl .x25519) / 9) + L_ss ≤ L_roKey →
      (32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey) →
      ∀ st' : stValTy, out.2 = some st' → ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey st') := by
  revert hout0; delta shcrFinishSendKC; intro hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨buV, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨uEV, huEV, hout⟩ := step_letV hw0 capG hout; obtain ⟨ppV, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
  simp only [pdUI, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step] at huEV
  obtain ⟨ekPk, hekPk, hout⟩ := step_bindV hw0 capG hout
  have hekPkL := gsupp_q_x25519Base_len hw0 capG _ _ hekPk.mem
  obtain ⟨dh1, hdh1, hout⟩ := step_bindV hw0 capG hout; obtain ⟨dh2, hdh2, hout⟩ := step_bindV hw0 capG hout
  obtain ⟨dh3, hdh3, hout⟩ := step_bindV hw0 capG hout; obtain ⟨dh4, hdh4, hout⟩ := step_bindV hw0 capG hout
  have hdh1L := gsupp_q_x25519_len hw0 capG _ _ hdh1.mem; have hdh2L := gsupp_q_x25519_len hw0 capG _ _ hdh2.mem
  have hdh3L := gsupp_q_x25519_len hw0 capG _ _ hdh3.mem; have hdh4L := gsupp_q_x25519_len hw0 capG _ _ hdh4.mem
  obtain ⟨dr, hdr, hout⟩ := step_bindV hw0 capG hout
  have hdr32 := gsupp_hkdfOrRoC_true_32 hw0 capG K_ro st _ _ (by shcr_ev hst) hdr
  obtain ⟨ephPk, hephPk, hout⟩ := step_bindV hw0 capG hout
  have hephPkL := gsupp_q_x25519Base_len hw0 capG _ _ hephPk.mem
  obtain ⟨dhR, hdhR, hout⟩ := step_bindV hw0 capG hout
  have hdhRL := gsupp_q_x25519_len hw0 capG _ _ hdhR.mem
  obtain ⟨rkOut, hrkOut, hout⟩ := step_bindV hw0 capG hout
  have hrk32 := gsupp_rootRoC_32 hw0 capG K_ro st _ _ _ (by shcr_ev hst) hrkOut
  obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout
  obtain ⟨ck11, hck11, hout⟩ := step_bindV hw0 capG hout
  have hck11L := gsupp_q_chainKdfNext_len hw0 capG _ _ hck11.mem
  obtain ⟨sp?, hsp?, hout⟩ := step_bindV hw0 capG hout
  rcases step_caseOptV hw0 capG hout with ⟨_, hnone⟩ | ⟨sp, hspEq, hout⟩
  · have hret := inGsuppL_ret hw0 capG _ _ hnone
    refine ⟨Or.inl (by have hf := congrArg Prod.fst hret; dsimp only [aNone, mapExpr, Expr.eval] at hf; exact hf), fun _ _ _ _ _ hst' => ?_⟩
    have hs := congrArg Prod.snd hret; simp only [eval_mapExpr_pair, eval_mapExpr_none] at hs
    exact False.elim (not_some_eq_none (hst'.symm.trans hs))
  · simp only [eval_mapExpr_v_vz] at hspEq
    have hsp2L := (gsupp_q_spqrInitSend_len hw0 capG _ _ (hspEq ▸ hsp?.mem)).2
    obtain ⟨_, _, hout⟩ := step_bindV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
    obtain ⟨ct, hct, hout⟩ := step_bindV hw0 capG hout
    have hctL := gsupp_q_aeadEnc_len hw0 capG _ _ hct.mem
    obtain ⟨wmV, hwmV, hout⟩ := step_letV hw0 capG hout; obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
    obtain ⟨_, _, hout⟩ := step_letV hw0 capG hout
    have hret := inGsuppL_ret hw0 capG _ _ hout
    have hwm_ik : wmV.1.1 = ((mapExpr (v d)).eval ρ).2.2.2.1.2.1 := by
      rw [hwmV]; simp only [hdMk, peIkAPk, eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz, huEV]
    have hwm_ek : wmV.1.2.1.length ≤ capG (.inl .x25519Base) / 9 := by rw [hwmV]; shcr_evf hdMk, hekPkL
    have hwm_sc2 : wmV.1.2.2.2.2.2 = ((mapExpr (v sc)).eval ρ).2 := by
      rw [hwmV]; simp only [hdMk, eval_mapExpr_pair, eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step]
    have hwm_eph : wmV.2.1.length ≤ capG (.inl .x25519Base) / 9 := by rw [hwmV]; shcr_evf hdMk, hephPkL
    have hwm_spqr : wmV.2.2.1.length ≤ capG (.inr (.spqrInitSend 32 8192)) / 9 := by rw [hwmV]; shcr_evf hdMk, hsp2L
    have hwm_ct : wmV.2.2.2.length ≤ capG (.inr (.aeadEnc 8318 4096 8184)) / 9 := by rw [hwmV]; shcr_evf hdMk, hctL
    constructor
    · have hf := congrArg Prod.fst hret
      simp only [eval_mapExpr_pair, eval_mapExpr_eCaseOpt, eval_mapExpr_v_step] at hf
      rw [hf]; cases ppV with
      | none =>
          right; right
          exact ⟨dr.1, rkOut.1.1, ck11, wmV, rfl, hdr32.1, hdr32.2.1, hdr32.2.2, hrk32.1,
            hck11L, hwm_ik, hwm_ek, hwm_sc2, hwm_eph, hwm_spqr, hwm_ct⟩
      | some _ => right; left; exact ⟨wmV, rfl, hwm_ik, hwm_ek, hwm_sc2, hwm_eph, hwm_spqr, hwm_ct⟩
    · intro L_ss hsc1 hRoFit hRtFit st' hst'
      have hdrL := gsupp_hkdfOrRoC_true hw0 capG K_ro st _ _ (L_roKey := L_roKey)
        ((eval_buildSecretsE_len_le _ _ _ _ _ _
          (L1 := capG (.inl .x25519) / 9) (L2 := capG (.inl .x25519) / 9) (L3 := capG (.inl .x25519) / 9) (L4 := capG (.inl .x25519) / 9) (Lss := L_ss)
          (by shcr_ev hdh1L) (by shcr_ev hdh2L) (by shcr_ev hdh3L)
          (fun b hb => by
            simp only [buOpkB, eval_mapExpr_eCaseOpt, eval_mapExpr_some, eval_mapExpr_none,
              eval_mapExpr_fst, eval_mapExpr_snd, eval_mapExpr_v_step, eval_mapExpr_v_vz] at hb
            cases hop : buV.2.2.2.2.1 <;> rw [hop] at hb <;> [cases hb; exact Option.some.inj hb ▸ hdh4L]) (by shcr_ev hsc1)).trans (by omega))
        (by shcr_ev hst.ro_ok) hdr.mem
      have hrkL := gsupp_rootRoC hw0 capG K_ro st _ _ _ (L_rtKey := L_rtKey)
        (by shcr_ev (hdr32.1.trans hRtFit.1)) (by shcr_ev (hdhRL.trans hRtFit.2)) (by shcr_ev hst.root_ok) hrkOut.mem
      have hs := congrArg Prod.snd hret; simp only [eval_mapExpr_pair, eval_mapExpr_some] at hs
      rw [(Option.some.inj (hs.symm.trans hst')).symm]; dsimp only [stUpd, stMk, mapExpr, Expr.eval]
      exact ⟨by shcr_evf stPrin, hst.prin_ok, by shcr_evf stSpks, hst.spks_ok,
        by shcr_evf stOpks, hst.opks_ok, by shcr_ev hdrL.2, by shcr_ev hrkL.2⟩

theorem gsupp_shcrFinishSendKC (K_on K_ro : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32)))) (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_ss : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    (hsc1 : ((mapExpr (v sc)).eval ρ).1.length ≤ L_ss)
    (hRoFit : 32 + 4 * (capG (.inl .x25519) / 9) + L_ss ≤ L_roKey)
    (hRtFit : 32 ≤ L_rtKey ∧ capG (.inl .x25519) / 9 ≤ L_rtKey)
    {out : (embedTy FinTy).denote} (hout0 : InGsuppL hw0 capG (shcrFinishSendKC K_on K_ro st d ks sc) ρ out) :
    ∀ st' : stValTy, out.2 = some st' → ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey st' :=
  (gsupp_shcrFinishSendKC_core hw0 capG K_on K_ro st d ks sc ρ hst hout0).2 L_ss hsc1 hRoFit hRtFit

theorem gsupp_shcrFinishSendKC_resp_spec (K_on K_ro : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty lSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32)))) (sc : Var Γ₄ (.prod (B 32) (B 1568)))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] (ρ : Env (embedCtx Δ))
    {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey : Nat}
    (hst : ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey ((mapExpr (v st)).eval ρ))
    {out : (embedTy FinTy).denote} (hout0 : InGsuppL hw0 capG (shcrFinishSendKC K_on K_ro st d ks sc) ρ out) :
    ShcrFinishSendRespSpec capG ((mapExpr (v d)).eval ρ).2.2.2.1.2.1 ((mapExpr (v sc)).eval ρ).2 out.1 :=
  (gsupp_shcrFinishSendKC_core hw0 capG K_on K_ro st d ks sc ρ hst hout0).1

theorem dynX_shcrFinC_eq_zero {Γ₁ Γ₂ Γ₃ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (sid : Expr lOps Δ sessionIdTy) (pqspkPk : Expr lOps Δ (B 1568))
    (sc : Var Γ₂ (.prod (B 32) (B 1568))) (out : Var Γ₃ FinTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (hsid : legacyNoOpB sid = true) (hpq : legacyNoOpB pqspkPk = true) (ρ : Env (embedCtx Δ)) :
    dynX AG DS (trL hw0 (shcrFinC s sid pqspkPk sc out)) ρ ≤ 0 := by
  unfold shcrFinC letV caseOptV; dsimp only [Comp.letC]
  exact dynX_trL_letV_zero hw0 capG (.pair sid pqspkPk) _ ρ
    (ewL_eq_zero_of_noOp hw0 capG _ (by simp [legacyNoOpB, hsid, hpq]) ρ).le <|
    dynX_trL_caseOpt_zero hw0 capG (.snd (v out)) _ _ _ (Nat.zero_le 0)
      (fun _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le) (fun _ _ => (ewL_eq_zero_of_noOp hw0 capG _ rfl _).le)

theorem gsupp_shcrFinC {Γ₁ Γ₂ Γ₃ Δ : List (Ty lSig)}
    (s : Var Γ₁ shcrStTy) (sid : Expr lOps Δ sessionIdTy) (pqspkPk : Expr lOps Δ (B 1568))
    (sc : Var Γ₂ (.prod (B 32) (B 1568))) (out : Var Γ₃ FinTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (ρ : Env (embedCtx Δ)) {L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt : Nat}
    (hs : ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt ((mapExpr (v s)).eval ρ))
    (houtB : ∀ st' : stValTy, ((mapExpr (v out)).eval ρ).2 = some st' → ShcrBaseKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey st')
    {r : (embedTy SCS).denote} (hr : r ∈ gsupp _ AG (wireEval (trL hw0 (shcrFinC s sid pqspkPk sc out)) ρ)) :
    ShcrStKeyBounds L_ecPk L_kemPk L_kemSk L_roKey L_rtKey L_rrCt r.2 := by
  unfold shcrFinC letV caseOptV at hr; dsimp only [Comp.letC] at hr
  rcases mem_gsupp_trL_caseOpt hw0 capG _ _ _ _ (mem_gsupp_trL_letV hw0 capG (.pair sid pqspkPk) _ ρ hr) with
    ⟨_, hnone⟩ | ⟨b', hb', hsome⟩
  · rw [mem_gsupp_trL_ret hw0 capG _ _ hnone]; exact ⟨hs.base_ok, hs.tpk_ok, hs.tsk_ok, hs.rr_ok⟩
  · rw [mem_gsupp_trL_ret hw0 capG _ _ hsome]; exact ⟨houtB b' hb', hs.tpk_ok, hs.tsk_ok, hs.rr_ok⟩

end FinishSend
end MidBounds

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynXMid
