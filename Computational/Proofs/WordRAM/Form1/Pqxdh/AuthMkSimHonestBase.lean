/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# Honest-Run Answer Guard `HonestMkAns`, State Invariant `MkHonestSt`, & `LegWP` Subroutines (`AuthMkSimHonestBase`, `#18` / `#8`)

Untrusted proof-side module (`Computational/Proofs/`, `std3` axioms only). Establishes `HonestMkAns`
(`HonestPrimAns` on `.inl`, `True` on `.inr`), `supportWhere` → `gsupp` transfer onto `canonAuMkR`,
`MkHonestSt`, `mkHonestSt_raw_init`, and the `LegWP` / `MkLegWP` subroutines for `finishAuthRecvMkC`,
`finishAuthSendMkHC`, `finishRecvUnmatchedMkPreC`, `prfMkStepPostHC`, and `mkPostRunC`.
-/

public section
set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase

open Classical (propDecidable)
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery AuthResponse Bytes PreKeyMsg QueryBudget Setup authMaxMsgLen
  authMaxWireLen kyberCtLen kyberPkLen primImpl primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec msgKeysOfV pqAuthPrimIface
  pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (B PTag authRT authRdec pqPrimIface pqSig pqxdhOps preKeyMsgV)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext RSF RSH aRecvUnfresh ahsBase ahsUpd
  ahsfHybrid asOpkEntries asPrincipals asRoCache asRootRoCache asSpkBundles authHybridStateFixedTy
  authHybridStateTy authMkSaltCacheTy authRespTy authStateTy bindV bytesLen caseOptV caseSumV
  drKeyTy eCaseOpt eMap emptyAuthHybridStFixedE finishAuthHybridSendHC finishAuthRecvMkC
  finishAuthSendMkHC finishRecvUnmatchedMkPreC finishSendArgsTy handshakeHdrTy hdrKemCt hkdfRoC
  iasCk1_1 iasDrKey iasRk1 idealAuthSessionTy idealShadowTy keys6Ty letV liftPrimComp msgKeysTy
  natEq opkEntryTy peIkAPk pkmAeadCt pkmHdr pkmPqRatchetMsg preKeyBundleTy preKeyMsgTy
  prepareAuthHybridRecvHC preparedAuthRecvTy prfMkChalContTy prfMkCoreTy prfMkRecvContTy
  prfMkSendContTy prfMkStTy prfMkStepPostHC prfMkStepPreTy prfMsgKeysInitDslK principalEntryTy
  queryDeriveMk queryPrim recvFinishResTy recvFinishTagRunC recvFinishTagTy recvQTy rootRoC
  sampleChal samplePrim sessionIdTy spkBundleEntryTy stUpd v)
open Computational.Proofs.SignalPqxdh.AtomicLift (authRdec_embedVal embedTy embedVal_projVal
  projVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (emptyRoBothAvlE
  roBothAvlTy roListAtomicTy roRootListAtomicTy syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (mkPostRunC
  prfMkKindInitC shA)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (gsupp_mapQueryComp_subset_in)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (aeadDec_byte_len_le aeadEnc_byte_len_le
  authResponse_shortAns_of_queryFit chainKdf_byte_lens shortAnsAt_singleOracleSigma_iff
  sigSign_byte_len)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PrfMkTagInRange canonPrfMkC canonPrfMkQuery
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (MkAnsHonest PrimAnsHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (DrKeyBytes32 Pair32Bytes32
  RoBothAvlInv mem_gsupp_pure_iff roBothAvlInv_empty syncRoBothC_preserves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (DrKey32)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsupp2 (CanonGuardOK
  canonAuthPTagQuery_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPrimGsuppG (pqBaseSampFn_support_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthLegWP (LegWP SampOk pullAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimWP (MkLegWP mkLegWP_liftPrimComp
  mkLegWP_sound pullMkAns pullMkDom)

attribute [local instance] propDecidable

/-! ## §1. `HonestPrimAns`, `HonestMkAns`, `supportWhere` → `gsupp`, & `gsupp_canonAuMk_subset` -/
section GuardAndGsupp

@[expose] def HonestPrimAns : AnsPred pqAuthPrimIface :=
  fun g x y => ∃ a : primSpec.Range (g.enc x), PrimAnsHonest (g.enc x) a ∧ g.dec x a = y

@[expose] def HonestMkAns : AnsPred pqPrfMkIface
  | .inl t, x, y => HonestPrimAns t x y
  | .inr _, _, _ => True

theorem pullMkDom_true : pullMkDom (fun _ _ => True) = fun _ _ => True := by
  funext g x; rcases g with t | _
  · cases t <;> rfl
  · rfl

theorem supportWhere_sub_gsupp {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} (A : AnsPred I₁) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) :
    supportWhere (wireAnsPred (I := I₁) A) oa ⊆ gsupp I₁ A oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro y hy; simp only [supportWhere] at hy; subst hy; exact (mem_gsupp_pure_iff A).mpr rfl
  | query_bind t mx ih =>
      intro y hy; rcases t with u | ⟨g, x⟩
      · change y ∈ ⋃ v, supportWhere (wireAnsPred (I := I₁) A) (mx v) at hy
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hy
        have hy' := ih z hz
        simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hy' ⊢
        exact ⟨z, by simp, hy'⟩
      · change y ∈ ⋃ (a : (wireSpec I₁).Range ⟨g, x⟩) (_ : A g x a),
            supportWhere (wireAnsPred (I := I₁) A) (mx a) at hy
        simp only [Set.mem_iUnion, exists_prop] at hy; obtain ⟨a, ha, hv⟩ := hy
        have hy' := ih a hv
        simp only [gsupp, Set.mem_ofPred_eq, run_simulateQ_ansGuard_inr, mem_support_bind_iff] at hy' ⊢
        exact ⟨a, by simp, by simpa [ha] using hy'⟩

set_option linter.style.haveILetI false in
theorem supportWhere_mkHonest_sub_gsupp {w : ℕ} (hw6 : 6 ≤ w) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface (pqBaseSampFn w (by omega)))) α) :
    letI := (auMkWS w hw6).domCodec
    letI := (auMkWS w hw6).pairCodec
    let e := (auMkWS w hw6).wireIso
    supportWhere (fun q y => ∃ a, MkAnsHonest (e.toQ q) a ∧ e.ansBack q a = y) oa ⊆
      gsupp (reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) HonestMkAns oa := by
  letI := (auMkWS w hw6).domCodec
  letI := (auMkWS w hw6).pairCodec
  refine (supportWhere_mono (P' := wireAnsPred (I := reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) HonestMkAns) ?_ oa).trans
    (supportWhere_sub_gsupp (I₁ := reSampI pqPrfMkIface (pqBaseSampFn w (by omega))) HonestMkAns oa)
  rintro ⟨t | s, x⟩ y ⟨a, ha, rfl⟩
  · exact ⟨a, ha, rfl⟩
  · trivial

theorem gsupp_canonAuMk_subset {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hc : QueriesIn (PrfMkTagInRange tightWidths) c) (ρ : Env Γ) :
    gsupp (reSampI pqPrfMkIface (pqBaseSampFn w hw)) HonestMkAns
      (wireEval (reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths c)) ρ) ⊆
      gsupp pqPrfMkIface HonestMkAns (wireEval c ρ) := by
  have hf := pqBaseSampFn_support_subset w hw
  refine (gsupp_reSampC_subset (pqBaseSampFn w hw) hf HonestMkAns _ ρ).trans
    (gsupp_mapQueryComp_subset_in (canonPrfMkQuery tightWidths) (PrfMkTagInRange tightWidths)
      HonestMkAns HonestMkAns (fun g hg e ρ' => ?_) c hc ρ)
  rcases g with t0 | s
  · have hG : CanonGuardOK tightWidths HonestPrimAns HonestPrimAns t0 := by
      rcases t0 with a | a <;> cases a <;> exact fun _ _ h => h
    exact canonAuthPTagQuery_gsupp tightWidths
      (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e')
      HonestMkAns HonestMkAns HonestPrimAns HonestPrimAns
      (fun t' _ _ => gsupp_query_inr_subset HonestMkAns (.inl t') _)
      (fun t' _ _ y hy => mem_gsupp_query HonestMkAns (.inl t') _ y hy)
      t0 hg hG e ρ'
  · intro y _; exact mem_gsupp_query HonestMkAns (.inr s) (e.eval ρ') y trivial

theorem honest_x25519Base {x y : Bytes} (h : pullAns HonestPrimAns .x25519Base x y) : y.length = 32 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.x25519Base x := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using hP.x25519Base_len x

theorem honest_sigSign {m : ℕ+} {x : (PTag.sigSign m).dom.denote} {y : Bytes}
    (h : pullAns HonestPrimAns (.sigSign m) x y) : y.length = 64 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.sigSign x.1 x.2.1 x.2.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using sigSign_byte_len hP x.1 x.2.1 x.2.2

theorem honest_kemKeyGen {x : Bytes} {y : Bytes × Bytes}
    (h : pullAns HonestPrimAns .kemKeyGen x y) : y.1.length = 1568 ∧ y.2.length = 3168 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes × Bytes) = P.kemKeyGen x := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, kyberPkLen, hw] using hP.kemKeyGen_valid x

theorem honest_kemEncaps {x : Bytes × Bytes} {y : Option (Bytes × Bytes)}
    (h : pullAns HonestPrimAns .kemEncaps x y) {ss ct : Bytes} (hy : y = some (ss, ct)) :
    ss.length = 32 ∧ ct.length = 1568 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Option (Bytes × Bytes)) = P.kemEncaps x.1 x.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  exact hP.kemEncaps_len x.1 x.2 ss ct (by simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using hy)

theorem honest_kemDecaps {x : Bytes × Bytes} {y : Option Bytes}
    (h : pullAns HonestPrimAns .kemDecaps x y) {ss : Bytes} (hy : y = some ss) : x.2.length = kyberCtLen := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Option Bytes) = P.kemDecaps x.1 x.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, _root_.ReductionDsl.PTag.enc] at hu; exact hu)
  have hy' : P.kemDecaps x.1 x.2 = some ss := by simpa [AuthPTag.dec, _root_.ReductionDsl.PTag.dec, hw] using hy
  by_contra hne; rw [hP.kemDecaps_len_reject x.1 x.2 hne] at hy'; cases hy'

theorem honest_chainKdfNext {x y : Bytes} (h : pullAns HonestPrimAns .chainKdfNext x y) : y.length = 32 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.chainKdfNext x := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using (chainKdf_byte_lens hP x).2

theorem honest_spqrInitSend {p c : ℕ+} {x : Bytes × Bytes} {y : Option (Bytes × Option Bytes × Bytes)}
    (h : pullAns HonestPrimAns (.spqrInitSend p c) x y) (hk : x.1.length ≤ 32) (hr : x.2.length ≤ 32)
    {stA : Bytes} {salt? : Option Bytes} {pqMsg : Bytes} (hy : y = some (stA, salt?, pqMsg)) : pqMsg.length ≤ 8192 := by
  obtain ⟨w, ⟨P, _, hSpqr, hu⟩, rfl⟩ := h
  have hw : (w : Option (Bytes × Option Bytes × Bytes)) = P.spqrInitSend x.1 x.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  have hy' : P.spqrInitSend x.1 x.2 = some (stA, salt?, pqMsg) := by
    simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using hy
  have hm := (hSpqr.1 x.1 x.2 stA salt? pqMsg hy').2; omega

theorem honest_aeadEnc {a m c : ℕ+} {x : (PTag.aeadEnc a m c).dom.denote} {y : Bytes}
    (h : pullAns HonestPrimAns (.aeadEnc a m c) x y) : y.length ≤ x.2.2.length + 24 := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Bytes) = P.aeadEnc (msgKeysOfV x.1) x.2.1 x.2.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using aeadEnc_byte_len_le hP _ x.2.1 x.2.2

theorem honest_aeadDec {a c m : ℕ+} {x : (PTag.aeadDec a c m).dom.denote} {y : Option Bytes}
    (h : pullAns HonestPrimAns (.aeadDec a c m) x y) {pt : Bytes} (hy : y = some pt) : pt.length ≤ x.2.2.length := by
  obtain ⟨w, ⟨P, hP, _, hu⟩, rfl⟩ := h
  have hw : (w : Option Bytes) = P.aeadDec (msgKeysOfV x.1) x.2.1 x.2.2 := (mem_support_pure_iff _ _).mp
    (by dsimp only [primImpl, AuthPTag.enc, FirstMsgPTag.enc] at hu; exact hu)
  exact aeadDec_byte_len_le hP _ x.2.1 x.2.2 pt (by simpa [AuthPTag.dec, FirstMsgPTag.dec, hw] using hy)

end GuardAndGsupp

/-! ## §2. `MkHonestSt`, `RespFit`, `mkHonestSt_raw_init`, & `LegWP` / `MkLegWP` Combinators -/
section HonestStateAndWP

abbrev MkSt : Ty pqAtomicSig := .prod (.prod (embedTy prfMkStTy) roBothAvlTy) shA
abbrev prinListV (st : authStateTy.denote) : List (ℕ × principalEntryTy.denote) := st.2.2.1
abbrev spkListV (st : authStateTy.denote) : List ((ℕ × ℕ) × spkBundleEntryTy.denote) := st.2.2.2.1
abbrev opkListV (st : authStateTy.denote) : List ((ℕ × ℕ × ℕ) × opkEntryTy.denote) := st.2.2.2.2.1
abbrev roListV (st : authStateTy.denote) : List (Bytes × drKeyTy.denote) := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev rootListV (st : authStateTy.denote) : List ((Bytes × Bytes) × (Bytes × Bytes)) := st.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev iasDrKeyV (s : idealAuthSessionTy.denote) : drKeyTy.denote := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev iasRk1V (s : idealAuthSessionTy.denote) : Bytes := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
abbrev iasCk11V (s : idealAuthSessionTy.denote) : Bytes := s.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[expose] def PrinEntryOK (pe : principalEntryTy.denote) : Prop :=
  pe.1.length ≤ 32 ∧ pe.2.1.length ≤ 32 ∧ pe.2.2.1.length ≤ 32 ∧ pe.2.2.2.1.length ≤ 32
@[expose] def SpkEntryOK (sb : spkBundleEntryTy.denote) : Prop :=
  sb.1.length ≤ 32 ∧ sb.2.1.length ≤ 32 ∧ sb.2.2.1.length ≤ 64 ∧
    sb.2.2.2.1.length ≤ 3168 ∧ sb.2.2.2.2.1.length ≤ 1568 ∧ sb.2.2.2.2.2.1.length ≤ 64
@[expose] def OpkEntryOK (oe : opkEntryTy.denote) : Prop := oe.1.length ≤ 32 ∧ oe.2.1.length ≤ 32

structure CkBaseInv (st : authStateTy.denote) : Prop where
  prin_ok : ∀ e ∈ prinListV st, PrinEntryOK e.2
  spk_ok : ∀ e ∈ spkListV st, SpkEntryOK e.2
  opk_ok : ∀ e ∈ opkListV st, OpkEntryOK e.2
  ro_ok : ∀ e ∈ roListV st, DrKeyBytes32 e.2
  root_ok : ∀ e ∈ rootListV st, Pair32Bytes32 e.2

abbrev CkFhstInv (fhst : authHybridStateFixedTy.denote) : Prop := CkBaseInv fhst.1.1
@[expose] def CkShadowInv (sh : idealShadowTy.denote) : Prop :=
  ∀ p ∈ sh, DrKeyBytes32 (iasDrKeyV p.1) ∧ (iasRk1V p.1).length ≤ 32 ∧ (iasCk11V p.1).length ≤ 32

@[expose] def MkHonestSt (s : MkSt.denote) : Prop :=
  CkFhstInv (projVal authHybridStateFixedTy s.1.1.2.2.2.2) ∧
  CkShadowInv (projVal idealShadowTy s.2) ∧
  (∃ L m hBnd, RoBothAvlInv L m hBnd s.1.2)

@[expose] def RespFitR {S : Setup} (q : AuthQuery S) (r : AuthResponse) : Prop :=
  match q, r with
  | _, .noneResp | _, .recvHonestResp => True
  | _, .initPrinResp a b | _, .corrResp a b | _, .rootKdfResp a b => a.length ≤ 32 ∧ b.length ≤ 32
  | _, .pkResp pk => pk.length ≤ 32
  | _, .drKeyResp dk => dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32
  | _, .bundleResp b =>
      b.ikB.length ≤ 32 ∧ b.spkB.length ≤ 32 ∧ b.spkSig.length ≤ 64 ∧
      (∀ p, b.opkB? = some p → p.2.length ≤ 32) ∧ b.pqspkB.length ≤ 1568 ∧ b.pqspkSig.length ≤ 64
  | .sendOPK _ _ _ m0 m1, .sendFreshResp m | .sendNoOPK _ _ _ m0 m1, .sendFreshResp m =>
      m0.length = m1.length ∧ m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧
      m.hdr.kemCt.length ≤ 1568 ∧ m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧
      m.aeadCt.length ≤ m0.length + 24
  | .sendOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m | .sendNoOPK _ _ _ m0 m1, .sendUnfreshResp dk rk ck m =>
      m0.length = m1.length ∧ dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧
      dk.pqrKey.length ≤ 32 ∧ rk.length ≤ 32 ∧ ck.length ≤ 32 ∧
      m.hdr.ikAPk.length ≤ 32 ∧ m.hdr.ekAPk.length ≤ 32 ∧ m.hdr.kemCt.length ≤ 1568 ∧
      m.ephAPk.length ≤ 32 ∧ m.pqRatchetMsg.length ≤ 8192 ∧ m.aeadCt.length ≤ m0.length + 24
  | .recvOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt | .recvNoOPK _ _ _ msg, .recvUnfreshResp dk rk ck pt =>
      msg.hdr.kemCt.length = kyberCtLen ∧
      dk.rootKey.length ≤ 32 ∧ dk.chainKey.length ≤ 32 ∧ dk.pqrKey.length ≤ 32 ∧
      rk.length ≤ 32 ∧ ck.length ≤ 32 ∧ pt.length ≤ msg.aeadCt.length
  | _, _ => False

abbrev RespFit {S : Setup} (q : AuthQuery S) (r : authRespTy.denote) : Prop := RespFitR q (authRdec r)

theorem encode_rdec_le_of_respFit {S : Setup} {n : ℕ} (hn : authWireMin ≤ n)
    (t : AuthQuery S) (ht : ((authGame S).encQ t).length ≤ n)
    (r : (authCodec S).R.denote) (hr : RespFit t (projVal authRT r)) :
    (BitCodec.encode ((authCodec S).rdec t r)).length ≤ n := by
  have heq : (authCodec S).rdec t r = authRdec (projVal authRT r) := by
    conv_lhs => rw [← embedVal_projVal authRT r]
    exact authRdec_embedVal S t _
  rw [heq]; unfold RespFit at hr; generalize authRdec (projVal authRT r) = ar at hr ⊢
  have hS := authResponse_shortAns_of_queryFit S hn t ht ar (by cases ar <;> cases t <;> exact hr)
  unfold _root_.MainSecurity.ShortAns at hS; rwa [shortAnsAt_singleOracleSigma_iff] at hS

theorem drKey32_to_bytes32 {dk : Bytes × Bytes × Bytes} (h : DrKey32 dk) :
    DrKeyBytes32 (dk.1, (dk.2.1, dk.2.2)) := ⟨h.1.le, h.2.1.le, h.2.2.le⟩

theorem syncRoBothC_preserves_ex {cap : ℕ} {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (rootListE : Expr pqAtomicOps Γ roRootListAtomicTy)
    (roBothE : Expr pqAtomicOps Γ roBothAvlTy) (ρ : Env Γ)
    (ht : ∃ L m hBnd, RoBothAvlInv L m hBnd (roBothE.eval ρ))
    (hRo : ∀ kv ∈ roListE.eval ρ, DrKeyBytes32 kv.2) (hRoot : ∀ kv ∈ rootListE.eval ρ, Pair32Bytes32 kv.2)
    {both' : roBothAvlTy.denote}
    (hb : both' ∈ gsupp pqPrfMkIface HonestMkAns
      (wireEval (syncRoBothC (I := pqPrfMkIface) cap roListE rootListE roBothE) ρ)) :
    ∃ L' m' hBnd', RoBothAvlInv L' m' hBnd' both' := by
  obtain ⟨L, m, hBnd, hInv⟩ := ht
  let Lro := ((roListE.eval ρ).head?.map fun kv => kv.1.length).getD 0
  let Lrt := ((rootListE.eval ρ).head?.map fun kv => max kv.1.1.length kv.1.2.length).getD 0
  refine ⟨max L (max Lro Lrt), _, _, syncRoBothC_preserves HonestMkAns cap roListE rootListE roBothE ρ
    (hInv.mono (Nat.le_max_left _ _) le_rfl le_rfl) (fun kv hkv => ?_) (fun kv hkv => ?_) hb⟩
  · have hmem : kv ∈ roListE.eval ρ := by cases h : roListE.eval ρ <;> simp_all
    exact ⟨le_trans (by simp [Lro, hkv]) (le_max_of_le_right (le_max_left _ _)), hRo kv hmem⟩
  · have hmem : kv ∈ rootListE.eval ρ := by cases h : rootListE.eval ρ <;> simp_all
    exact ⟨⟨le_trans (by simp [Lrt, hkv]) (le_max_of_le_right (le_max_right _ _)),
      le_trans (by simp [Lrt, hkv]) (le_max_of_le_right (le_max_right _ _))⟩, hRoot kv hmem⟩

private theorem ckFhstInv_empty {Γ : List (Ty pqSig)} (bE : Expr pqxdhOps Γ .bool) (ρ : Env Γ) :
    CkFhstInv ((emptyAuthHybridStFixedE bE).eval ρ) :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem mkKindInit_honest (S : Setup) (b : QueryBudget)
    (p : (Ty.unit.prod (.prod (embedTy prfMkStTy) roBothAvlTy)).denote)
    (hp : p ∈ gsupp pqPrfMkIface HonestMkAns (wireEval (prfMkKindInitC S b) (.cons () .nil))) :
    MkHonestSt (p.2, []) := by
  unfold prfMkKindInitC at hp; obtain ⟨u0, hu0, hp'⟩ := mem_gsupp_bind hp; have hp2 := mem_gsupp_pure hp'
  let kInit := prfMsgKeysInitDslK S b.q_total
  have hwp : MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True)) kInit (.cons () .nil)
      (fun q => CkFhstInv q.2.2.2.2.2) := by
    dsimp only [kInit, prfMsgKeysInitDslK, bindV, sampleChal, MkLegWP, Expr.eval, Env.get, v]
    exact fun _ _ _ _ => ckFhstInv_empty _ _
  have hPost := (mkLegWP_sound HonestMkAns (fun _ _ => True) kInit (.cons () .nil) _ hwp).2 u0 hu0
  have hProj : projVal (.prod .unit prfMkStTy) u0 = ((), projVal prfMkStTy u0.2) := rfl
  rw [hProj] at hPost
  rw [congrArg Prod.snd hp2]
  refine ⟨hPost, fun _ h => False.elim (List.not_mem_nil h), 0, 0, 0, ?_⟩
  simpa only [emptyRoBothAvlE, Expr.eval, Env.get] using
    roBothAvlInv_empty 0 (.cons u0 (.cons (t := .unit) () .nil))

@[expose] def mkInitC_raw (S : Setup) (b : QueryBudget) :
    Comp pqAtomicOps pqPrfMkIface [.unit] (.prod .unit MkSt) := shadowInitC (prfMkKindInitC S b) .nil

theorem mkInitC_raw_honest (S : Setup) (b : QueryBudget) (v : (Ty.unit.prod MkSt).denote)
    (hv : v ∈ gsupp pqPrfMkIface HonestMkAns (wireEval (mkInitC_raw S b) (.cons () .nil))) :
    MkHonestSt v.2 := by
  unfold mkInitC_raw shadowInitC at hv; obtain ⟨p, hp, hv1⟩ := mem_gsupp_bind hv
  rw [congrArg Prod.snd (mem_gsupp_pure hv1)]; exact mkKindInit_honest S b p hp

@[simp] theorem eval_v_refl {Γ : List (Ty pqSig)} {τ : Ty pqSig} (x : Var Γ τ) (ρ : Env Γ) :
    (@v Γ Γ τ (@Ext.refl Γ) x).eval ρ = ρ.get x := rfl
@[simp] theorem eval_v_step {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} {h : Ext Γ Δ} (x : Var Γ τ)
    (y : σ.denote) (ρ : Env Δ) :
    (@v Γ (σ :: Δ) τ (@Ext.step Γ Δ σ h) x).eval (.cons y ρ) = (@v Γ Δ τ h x).eval ρ := rfl
@[simp] theorem eval_bytesLen {Γ : List (Ty pqSig)} (w : ℕ+) (e : Expr pqxdhOps Γ (B w)) (ρ : Env Γ) :
    (bytesLen w e).eval ρ = (e.eval ρ).length := rfl
@[simp] theorem eval_natEq {Γ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ .nat) (ρ : Env Γ) :
    (natEq a b).eval ρ = (a.eval ρ == b.eval ρ) := rfl
@[simp] theorem eval_pkmAeadCt {Γ : List (Ty pqSig)} (m : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ) :
    (pkmAeadCt m).eval ρ = (m.eval ρ).2.2.2 := rfl
@[simp] theorem eval_pkmPqRatchetMsg {Γ : List (Ty pqSig)} (m : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ) :
    (pkmPqRatchetMsg m).eval ρ = (m.eval ρ).2.2.1 := rfl
@[simp] theorem eval_pkmHdr {Γ : List (Ty pqSig)} (m : Expr pqxdhOps Γ preKeyMsgTy) (ρ : Env Γ) :
    (pkmHdr m).eval ρ = (m.eval ρ).1 := rfl
@[simp] theorem eval_hdrKemCt {Γ : List (Ty pqSig)} (h : Expr pqxdhOps Γ handshakeHdrTy) (ρ : Env Γ) :
    (hdrKemCt h).eval ρ = (h.eval ρ).2.2.2.2.2 := rfl
@[simp] theorem eval_ahsBase {Γ : List (Ty pqSig)} (h : Expr pqxdhOps Γ authHybridStateTy) (ρ : Env Γ) :
    (ahsBase h).eval ρ = (h.eval ρ).1 := rfl
@[simp] theorem eval_ahsfHybrid {Γ : List (Ty pqSig)} (h : Expr pqxdhOps Γ authHybridStateFixedTy) (ρ : Env Γ) :
    (ahsfHybrid h).eval ρ = (h.eval ρ).1 := rfl
@[simp] theorem eval_peIkAPk {Γ : List (Ty pqSig)} (u : Expr pqxdhOps Γ principalEntryTy) (ρ : Env Γ) :
    (peIkAPk u).eval ρ = (u.eval ρ).2.1 := rfl
@[simp] theorem eval_iasDrKey {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) :
    (iasDrKey s).eval ρ = iasDrKeyV (s.eval ρ) := rfl
@[simp] theorem eval_iasRk1 {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) :
    (iasRk1 s).eval ρ = iasRk1V (s.eval ρ) := rfl
@[simp] theorem eval_iasCk1_1 {Γ : List (Ty pqSig)} (s : Expr pqxdhOps Γ idealAuthSessionTy) (ρ : Env Γ) :
    (iasCk1_1 s).eval ρ = iasCk11V (s.eval ρ) := rfl
@[simp] theorem eval_asPrincipals {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) :
    (asPrincipals st).eval ρ = prinListV (st.eval ρ) := rfl
@[simp] theorem eval_asSpkBundles {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) :
    (asSpkBundles st).eval ρ = spkListV (st.eval ρ) := rfl
@[simp] theorem eval_asOpkEntries {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) :
    (asOpkEntries st).eval ρ = opkListV (st.eval ρ) := rfl
@[simp] theorem eval_asRoCache {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) :
    (asRoCache st).eval ρ = roListV (st.eval ρ) := rfl
@[simp] theorem eval_asRootRoCache {Γ : List (Ty pqSig)} (st : Expr pqxdhOps Γ authStateTy) (ρ : Env Γ) :
    (asRootRoCache st).eval ρ = rootListV (st.eval ρ) := rfl

theorem ckBaseInv_stUpd {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ authStateTy)
    (secb hasWon prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE ro root adv) (ρ : Env Γ)
    (hP : ∀ x ∈ prin.eval ρ, PrinEntryOK x.2) (hS : ∀ x ∈ spks.eval ρ, SpkEntryOK x.2)
    (hO : ∀ x ∈ opks.eval ρ, OpkEntryOK x.2) (hRo : ∀ x ∈ ro.eval ρ, DrKeyBytes32 x.2)
    (hRt : ∀ x ∈ root.eval ρ, Pair32Bytes32 x.2) :
    CkBaseInv ((stUpd e secb hasWon prin spks opks sess usedS usedO usedN kyb sOE sNE rOE rNE ro root adv).eval ρ) :=
  ⟨hP, hS, hO, hRo, hRt⟩

theorem ckBaseInv_ahsUpd {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ authHybridStateTy)
    (base initR recvR idealS) (ρ : Env Γ) (hb : CkBaseInv (base.eval ρ)) :
    CkBaseInv ((ahsUpd e base initR recvR idealS).eval ρ).1 := hb

abbrev LegWPH {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ) (P : t.denote → Prop) : Prop :=
  LegWP (pullAns HonestPrimAns) (fun _ _ => True) c ρ P

theorem legWP_letU {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : ∀ x : a.denote, LegWPH (k .zero) (.cons x ρ) P) : LegWPH (letV e k) ρ P := h (e.eval ρ)

theorem legWP_letE {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : ∀ x : a.denote, x = e.eval ρ → LegWPH (k .zero) (.cons x ρ) P) : LegWPH (letV e k) ρ P := h (e.eval ρ) rfl

theorem legWP_letas {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (v₀ : a.denote) (he : e.eval ρ = v₀) (h : LegWPH (k .zero) (.cons v₀ ρ) P) : LegWPH (letV e k) ρ P := by
  dsimp only [LegWPH, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, LegWP]; rwa [he]

theorem legWP_letV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ a} {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (h : LegWPH (k .zero) (.cons (e.eval ρ) ρ) P) : LegWPH (letV e k) ρ P := h

theorem legWP_triv_true {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (ρ : Env Γ) : LegWPH c ρ (fun _ => True) := by
  induction c with
  | ret _ => trivial
  | sample _ _ => exact fun _ _ => trivial
  | query _ _ => exact ⟨trivial, fun _ _ => trivial⟩
  | bind c k ihc ihk => exact LegWP.mono c (fun x _ => ihk (.cons x ρ)) (ihc ρ)
  | ite b c d ihc ihd =>
      dsimp only [LegWPH, LegWP]; split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e n s ihn ihs =>
      dsimp only [LegWPH, LegWP]; cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e l r ihl ihr =>
      dsimp only [LegWPH, LegWP]; cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | findM _ _ _ ih => exact ⟨fun x _ => ih (.cons x ρ), trivial, fun _ _ => trivial⟩
  | anyM _ _ _ ih => exact ⟨fun x _ => ih (.cons x ρ), trivial, trivial⟩
  | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih => exact ⟨fun x _ => ih (.cons x ρ), fun _ => trivial⟩
  | iter _ _ _ ih => exact ⟨fun a => ih (.cons a ρ), fun _ => trivial⟩
  | foldM _ _ _ _ ih => exact ⟨fun x _ acc => ih (.cons x (.cons acc ρ)), fun _ => trivial⟩

theorem legWP_bindV_triv {Γ : List (Ty pqSig)} {a b : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ a)
    {k : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ x : a.denote, LegWPH (k .zero) (.cons x ρ) P) : LegWPH (bindV c k) ρ P :=
  LegWP.mono c (fun x _ => hk x) (legWP_triv_true c ρ)

theorem legWP_ite {Γ : List (Ty pqSig)} {a : Ty pqSig}
    {cond : Expr pqxdhOps Γ .bool} {c d : Comp pqxdhOps pqPrimIface Γ a} {ρ : Env Γ} {P : a.denote → Prop}
    (hc : cond.eval ρ = true → LegWPH c ρ P) (hd : cond.eval ρ = false → LegWPH d ρ P) :
    LegWPH (.ite cond c d) ρ P := by
  dsimp only [LegWPH, LegWP]; cases hb : cond.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [exact hd hb; exact hc hb]

theorem legWP_caseOptV {Γ : List (Ty pqSig)} {a b : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt a)} {kn : Comp pqxdhOps pqPrimIface Γ b}
    {ks : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hn : e.eval ρ = none → LegWPH kn ρ P) (hs : ∀ x, e.eval ρ = some x → LegWPH (ks .zero) (.cons x ρ) P) :
    LegWPH (caseOptV e kn ks) ρ P := by
  dsimp only [LegWPH, caseOptV, LegWP]; cases he : e.eval ρ <;> [exact hn he; exact hs _ he]

theorem legWP_caseSumV {Γ : List (Ty pqSig)} {a b c : Ty pqSig}
    {e : Expr pqxdhOps Γ (.sum a b)} {kl : Var (a :: Γ) a → Comp pqxdhOps pqPrimIface (a :: Γ) c}
    {kr : Var (b :: Γ) b → Comp pqxdhOps pqPrimIface (b :: Γ) c} {ρ : Env Γ} {P : c.denote → Prop}
    (hl : ∀ x, e.eval ρ = .inl x → LegWPH (kl .zero) (.cons x ρ) P)
    (hr : ∀ y, e.eval ρ = .inr y → LegWPH (kr .zero) (.cons y ρ) P) :
    LegWPH (caseSumV e kl kr) ρ P := by
  dsimp only [LegWPH, caseSumV, LegWP]; cases he : e.eval ρ <;> [exact hl _ he; exact hr _ he]

theorem legWP_sample {Γ : List (Ty pqSig)} {s} {b : Ty pqSig}
    {k : Var (s.ty :: Γ) s.ty → Comp pqxdhOps pqPrimIface (s.ty :: Γ) b} {ρ : Env Γ} {P : b.denote → Prop}
    (hk : ∀ x : s.ty.denote, SampOk s x → LegWPH (k .zero) (.cons x ρ) P) :
    LegWPH (bindV (samplePrim s) k) ρ P := hk

theorem legWP_query {Γ : List (Ty pqSig)} (g : PTag)
    {e : Expr pqxdhOps Γ g.dom} {b : Ty pqSig}
    {k : Var (g.cod :: Γ) g.cod → Comp pqxdhOps pqPrimIface (g.cod :: Γ) b} {ρ : Env Γ}
    {P : b.denote → Prop}
    (hk : ∀ y : g.cod.denote, pullAns HonestPrimAns g (e.eval ρ) y → LegWPH (k .zero) (.cons y ρ) P) :
    LegWPH (bindV (queryPrim g e) k) ρ P := ⟨trivial, hk⟩

theorem legWP_hkdfRoC_bytes {K : ℕ} {Γ Δ : List (Ty pqSig)}
    {st : Var Γ authStateTy} [Ext Γ Δ] {sec : Expr pqxdhOps Δ (B 192)} {ρ : Env Δ}
    (hRo : ∀ e ∈ roListV ((v st).eval ρ), DrKeyBytes32 e.2)
    {Q : (drKeyTy.denote × List (Bytes × drKeyTy.denote)) → Prop}
    (hQ : ∀ drOut, DrKeyBytes32 drOut.1 ∧ (∀ e ∈ drOut.2, DrKeyBytes32 e.2) → Q drOut) :
    LegWPH (hkdfRoC K st sec) ρ Q := by
  unfold LegWPH hkdfRoC
  simp only [letV, caseOptV, bindV, samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, LegWP, SampOk]
  split
  · exact fun dk hdk => hQ _ ⟨drKey32_to_bytes32 hdk, fun e he => by
      simp only [Expr.eval, eval_asRoCache] at he
      rcases List.mem_cons.mp he with rfl | hm <;> [exact drKey32_to_bytes32 hdk; exact hRo e hm]⟩
  · rename_i p hf
    simp only [Expr.eval, eval_asRoCache] at hf ⊢
    exact hQ _ ⟨hRo p (List.mem_of_mem_take (List.mem_of_find?_eq_some hf)), hRo⟩

theorem legWP_rootRoC_bytes {K : ℕ} {Γ Δ : List (Ty pqSig)}
    {st : Var Γ authStateTy} [Ext Γ Δ] {rk dh : Expr pqxdhOps Δ (B 32)} {ρ : Env Δ}
    (hRt : ∀ er ∈ rootListV ((v st).eval ρ), Pair32Bytes32 er.2)
    {Q : ((Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) → Prop}
    (hQ : ∀ rkOut, rkOut.1.1.length ≤ 32 ∧ (∀ er ∈ rkOut.2, Pair32Bytes32 er.2) → Q rkOut) :
    LegWPH (rootRoC K st rk dh) ρ Q := by
  unfold LegWPH rootRoC
  simp only [letV, caseOptV, bindV, samplePrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, LegWP, SampOk]
  split
  · exact fun rk1 hrk1 ck1 hck1 => hQ _ ⟨hrk1.le, fun er her => by
      simp only [Expr.eval, eval_asRootRoCache] at her
      rcases List.mem_cons.mp her with rfl | hm <;> [exact ⟨hrk1.le, hck1.le⟩; exact hRt er hm]⟩
  · rename_i p hf
    simp only [Expr.eval, eval_asRootRoCache] at hf ⊢
    exact hQ _ ⟨(hRt p (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))).1, hRt⟩

@[expose] def RecvTagInv : recvFinishTagTy.denote → Prop
  | Sum.inl opkT => CkBaseInv opkT.2.2.2.2.2.2.1
  | Sum.inr noOpkT => CkBaseInv noOpkT.2.2.2.2.2.1

theorem legWP_recvFinishTagRunC {S : Setup} {K : ℕ}
    {Γ₁ Δ : List (Ty pqSig)} (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] (ρ : Env Δ) (q : AuthQuery S)
    (hTag : RecvTagInv ((v tag).eval ρ))
    (hRes : ∀ drKey rk1 ck11 pt roC rootC, res?.eval ρ = some (drKey, rk1, ck11, pt, roC, rootC) →
      RespFit q ((aRecvUnfresh (.var .zero) (.var (.succ .zero))
          (.var (.succ (.succ .zero))) (.var (.succ (.succ (.succ .zero))))).eval
          (.cons drKey (.cons rk1 (.cons ck11 (.cons pt .nil))))) ∧
        (∀ e ∈ roC, DrKeyBytes32 e.2) ∧ (∀ e ∈ rootC, Pair32Bytes32 e.2))
    {P : RSH.denote → Prop} (hOut : ∀ rsh : RSH.denote, RespFit q rsh.1 ∧ CkBaseInv rsh.2.1 → P rsh) :
    LegWPH (recvFinishTagRunC S K tag res?) ρ P := by
  unfold recvFinishTagRunC
  refine legWP_letE fun rv? hrv? => legWP_caseSumV (fun opkT htg => ?_) (fun noOpkT htg => ?_)
  · simp only [eval_v_step] at htg; rw [htg] at hTag; dsimp only [RecvTagInv] at hTag
    rcases opkT with ⟨kjo, kE, bE, oE, usedT, msg, hstDec⟩
    (iterate 6 (apply legWP_letU; intro _))
    refine legWP_letas hstDec rfl <| legWP_letas hstDec.1 rfl <| legWP_caseOptV (fun _ => hOut _ ⟨trivial, hTag⟩) fun rv hrv => ?_
    simp only [eval_v_step, eval_v_refl, Env.get] at hrv; rcases rv with ⟨drKey, rk1, ck11, pt, roC, rootC⟩
    obtain ⟨hRespU, hroC, hrtC⟩ := hRes drKey rk1 ck11 pt (roC) rootC (hrv?.symm.trans hrv)
    refine legWP_letas drKey rfl <| legWP_letas rk1 rfl <| legWP_letas ck11 rfl <| legWP_letas pt rfl <|
      legWP_letas roC rfl <| legWP_letas rootC rfl <| legWP_letE fun opks' hopks' => ?_
    have hopkOK : ∀ e ∈ opks', OpkEntryOK e.2 := by
      rw [hopks']; intro e he; simp only [eMap, Expr.eval, eval_asOpkEntries, eval_v_step, eval_v_refl, Env.get, List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he; have h0 := hTag.opk_ok e0 (List.mem_of_mem_take he0); split_ifs <;> exact h0
    refine legWP_bindV_triv _ fun _ => legWP_caseOptV
      (fun _ => hOut _ ⟨by simpa [aRecvUnfresh, Expr.eval, Env.get] using hRespU, ckBaseInv_ahsUpd _ _ _ _ _ _
        (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
          (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
      (fun _ _ => legWP_ite
        (fun _ => legWP_letU fun _ => legWP_bindV_triv _ fun _ => legWP_letU fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
          (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
        (fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
          (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hopkOK) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩))
  · simp only [eval_v_step] at htg; rw [htg] at hTag; dsimp only [RecvTagInv] at hTag
    rcases noOpkT with ⟨kjl, kE, bE, usedT, msg, hstDec⟩
    (iterate 5 (apply legWP_letU; intro _))
    refine legWP_letas hstDec rfl <| legWP_letas hstDec.1 rfl <| legWP_caseOptV (fun _ => hOut _ ⟨trivial, hTag⟩) fun rv hrv => ?_
    simp only [eval_v_step, eval_v_refl, Env.get] at hrv; rcases rv with ⟨drKey, rk1, ck11, pt, roC, rootC⟩
    obtain ⟨hRespU, hroC, hrtC⟩ := hRes drKey rk1 ck11 pt roC rootC (hrv?.symm.trans hrv)
    refine legWP_letas drKey rfl <| legWP_letas rk1 rfl <| legWP_letas ck11 rfl <| legWP_letas pt rfl <|
      legWP_letas roC rfl <| legWP_letas rootC rfl <| legWP_bindV_triv _ fun _ => legWP_caseOptV
        (fun _ => hOut _ ⟨by simpa [aRecvUnfresh, Expr.eval, Env.get] using hRespU, ckBaseInv_ahsUpd _ _ _ _ _ _
          (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
            (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
        (fun _ _ => legWP_ite
          (fun _ => legWP_letU fun _ => legWP_bindV_triv _ fun _ => legWP_letU fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
            (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
              (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩)
          (fun _ => hOut _ ⟨trivial, ckBaseInv_ahsUpd _ _ _ _ _ _
            (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa [Env.get] using hTag.prin_ok) (by simpa [Env.get] using hTag.spk_ok)
              (by simpa [Env.get] using hTag.opk_ok) (by simpa [Env.get] using hroC) (by simpa [Env.get] using hrtC))⟩))

set_option linter.unusedSimpArgs false in
theorem legWP_finishAuthHybridSendHC {S : Setup} {K : ℕ} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) (q : AuthQuery S)
    (hBase : CkBaseInv ((v hst).eval ρ).1) (hSh : CkShadowInv ((v sh).eval ρ))
    (hArgs : let a := args.eval ρ
      let uE := a.2.1; let m01 := a.2.2.2.2.2.1; let keys6 := a.2.2.2.2.2.2.1
      let drKey := a.2.2.2.2.2.2.2.1; let rks4 := a.2.2.2.2.2.2.2.2.1
      let pqMsg := a.2.2.2.2.2.2.2.2.2.2.1; let aeadCt := a.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let roC := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rootC := a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      ((∃ u i bu, q = .sendOPK u i bu m01.1 m01.2) ∨ (∃ u i bu, q = .sendNoOPK u i bu m01.1 m01.2)) ∧
      m01.1.length = m01.2.length ∧ uE.2.1.length ≤ 32 ∧ keys6.2.1.length ≤ 32 ∧
      keys6.2.2.2.1.length ≤ 1568 ∧ keys6.2.2.2.2.2.length ≤ 32 ∧ pqMsg.length ≤ 8192 ∧
      aeadCt.length ≤ m01.1.length + 24 ∧ DrKeyBytes32 drKey ∧ rks4.1.length ≤ 32 ∧
      rks4.2.2.2.length ≤ 32 ∧ (∀ e ∈ roC, DrKeyBytes32 e.2) ∧ (∀ e ∈ rootC, Pair32Bytes32 e.2))
    {P : (RSH.denote × idealShadowTy.denote) → Prop}
    (hOut : ∀ out, RespFit q out.1.1 ∧ CkBaseInv out.1.2.1 ∧ CkShadowInv out.2 → P out) :
    LegWPH (finishAuthHybridSendHC S K hst sh args) ρ P := by
  obtain ⟨hq, hmEq, hikA, hekA, hkemCt, hephA, hpqMsg, hct, hdk, hrk, hck, hro, hrt⟩ := hArgs
  unfold finishAuthHybridSendHC
  set hst0 := (v hst).eval ρ; set sh0 := (v sh).eval ρ
  refine legWP_letE fun a0 ha0 => legWP_letas hst0.1 (by simp [hst0]) ?_
  rcases a0 with ⟨sid, uE, pp, isFresh, bu, ⟨m0, m1⟩, ⟨ekASk, ekAPk, ss, kemCt, ephASk, ephAPk⟩,
    drKey, ⟨rk1, ck1_0, mkSeed, ck1_1⟩, spqrSalt?, pqMsg, mks, ad, aeadCt, msgPlain, roC, rootC⟩
  simp only [← ha0] at hq hmEq hikA hekA hkemCt hephA hpqMsg hct hdk hrk hck hro hrt
  refine legWP_letas sid rfl <| legWP_letas uE (by simp [Expr.eval, Env.get]) <|
    legWP_letas pp (by simp [Expr.eval, Env.get]) <| legWP_letas isFresh (by simp [Expr.eval, Env.get]) <|
    legWP_letas bu (by simp [Expr.eval, Env.get]) <| legWP_letas (m0, m1) (by simp [Expr.eval, Env.get]) <|
    legWP_letas (ekASk, ekAPk, ss, kemCt, ephASk, ephAPk) (by simp [Expr.eval, Env.get]) <|
    legWP_letas drKey (by simp [Expr.eval, Env.get]) <|
    legWP_letas (rk1, ck1_0, mkSeed, ck1_1) (by simp [Expr.eval, Env.get]) <|
    legWP_letas spqrSalt? (by simp [Expr.eval, Env.get]) <| legWP_letas pqMsg (by simp [Expr.eval, Env.get]) <|
    legWP_letas mks (by simp [Expr.eval, Env.get]) <| legWP_letas ad (by simp [Expr.eval, Env.get]) <|
    legWP_letas aeadCt (by simp [Expr.eval, Env.get]) <| legWP_letas msgPlain (by simp [Expr.eval, Env.get]) <|
    legWP_letas roC (by simp [Expr.eval, Env.get]) <| legWP_letas rootC (by simp [Expr.eval, Env.get]) <|
    legWP_letas ekASk (by simp [Expr.eval, Env.get]) <| legWP_letas ekAPk (by simp [Expr.eval, Env.get]) <|
    legWP_letas ss (by simp [Expr.eval, Env.get]) <| legWP_letas kemCt (by simp [Expr.eval, Env.get]) <|
    legWP_letas ephASk (by simp [Expr.eval, Env.get]) <| legWP_letas ephAPk (by simp [Expr.eval, Env.get]) <|
    legWP_letas rk1 (by simp [Expr.eval, Env.get]) <| legWP_letas ck1_0 (by simp [Expr.eval, Env.get]) <|
    legWP_letas mkSeed (by simp [Expr.eval, Env.get]) <| legWP_letas ck1_1 (by simp [Expr.eval, Env.get]) ?_
  refine legWP_letV <| legWP_letV <| legWP_bindV_triv _ fun _ => legWP_bindV_triv _ fun _ => ?_
  (iterate 7 (apply legWP_letU; intro _))
  refine legWP_query .pow8 fun _ _ => legWP_query .pow8 fun _ _ =>
    legWP_bindV_triv _ fun _ => legWP_letU fun _ =>
      legWP_letE fun sh' hsh' => legWP_letE fun hst' hhst' => legWP_letE fun resp hresp => ?_
  refine hOut ((resp, hst'), sh') ⟨?_, ?_, fun p hp => ?_⟩
  · rw [hresp]; simp only [Expr.eval, eval_peIkAPk, eval_v_step, eval_v_refl, Env.get]
    split_ifs <;> rcases hq with ⟨u, i, bu', rfl⟩ | ⟨u, i, bu', rfl⟩ <;>
      first | exact ⟨hmEq, hikA, hekA, hkemCt, hephA, hpqMsg, hct⟩
            | exact ⟨hmEq, hdk.1, hdk.2.1, hdk.2.2, hrk, hck, hikA, hekA, hkemCt, hephA, hpqMsg, hct⟩
  · rw [hhst']; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (ckBaseInv_stUpd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by simpa [Env.get] using hBase.prin_ok) (by simpa [Env.get] using hBase.spk_ok)
      (by simpa [Env.get] using hBase.opk_ok) (by simpa [Env.get] using hro) (by simpa [Env.get] using hrt))
  · rw [hsh'] at hp; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get] at hp; split_ifs at hp
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact ⟨hdk, hrk, hck⟩
      · exact hSh p hmem
    · exact hSh p hp

set_option linter.unusedSimpArgs false in
theorem legWP_prepareAuthHybridRecvHC {S : Setup} {K : ℕ} (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy)
    (sh : Var Γ₃ idealShadowTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (msg0 : PreKeyMsg) (hMsg : ((v x).eval ρ).2.2.2 = preKeyMsgV msg0)
    (hBase : CkBaseInv ((v hst).eval ρ).1) (hSh : CkShadowInv ((v sh).eval ρ))
    {P : Option preparedAuthRecvTy.denote → Prop} (hNone : P none)
    (hSome : ∀ prep : preparedAuthRecvTy.denote,
      msg0.hdr.kemCt.length = kyberCtLen ∧ CkBaseInv prep.2.2.2.2.2.2.2.2.1.1 ∧
      (∀ s, prep.2.2.2.2.2.2.1 = some s →
        DrKeyBytes32 (iasDrKeyV s) ∧ (iasRk1V s).length ≤ 32 ∧ (iasCk11V s).length ≤ 32) ∧
      RecvTagInv prep.2.2.2.2.2.2.2.2.2 → P (some prep)) :
    LegWPH (prepareAuthHybridRecvHC S K opk hst x sh) ρ P := by
  unfold prepareAuthHybridRecvHC
  refine legWP_letas ((v hst).eval ρ).1 (by simp) <| legWP_ite (fun _ => hNone) fun _ =>
    legWP_letas (preKeyMsgV msg0) (by simpa [Expr.eval] using hMsg) <|
    legWP_letas (preKeyMsgV msg0).1 (by simp [Env.get]) <|
    legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_bindV_triv _ fun _ => legWP_ite (fun _ => hNone) fun _ =>
    legWP_caseOptV (fun _ => hNone) fun _ _ => legWP_caseOptV (fun _ => hNone) fun _ _ =>
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ => ?_
  cases opk with
  | true =>
      simp only [↓reduceIte]
      refine legWP_caseOptV (fun _ => hNone) fun _ _ => legWP_letU fun _ => legWP_ite (fun _ => hNone) fun _ =>
        legWP_query .isCanonical fun _ _ => legWP_query .isCanonical fun _ _ =>
        legWP_ite (fun _ => hNone) fun _ => legWP_query .kemDecaps fun _ hdec =>
        legWP_caseOptV (fun _ => hNone) fun _ hss => ?_
      have hkem : msg0.hdr.kemCt.length = kyberCtLen := by
        have h0 := honest_kemDecaps hdec hss; simpa [Expr.eval, Env.get, preKeyMsgV] using h0
      refine legWP_letU fun _ => legWP_letE fun hstDec hhstDec =>
        legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
        legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
        legWP_letU fun _ => legWP_query .x25519 fun _ _ => legWP_bindV_triv _ fun _ => ?_
      have hBaseD : CkBaseInv hstDec.1 := by rw [hhstDec]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (by simpa [Env.get] using hBase)
      (iterate 5 (apply legWP_letU; intro _))
      refine ⟨fun _ _ => legWP_triv_true _ _, ?_, fun m2 hm2 => ?_⟩
      · refine legWP_letas none rfl <| legWP_bindV_triv _ fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, (fun _ hs => by cases hs), ?_⟩
        rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
      · simp only [eval_v_step, eval_v_refl] at hm2; have hmOK := hSh m2 hm2
        refine legWP_letas (some m2.1) rfl <| legWP_bindV_triv _ fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, fun _ hs => ?_, ?_⟩
        · cases Option.some.inj hs; exact hmOK
        · rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine legWP_query .isCanonical fun _ _ => legWP_query .isCanonical fun _ _ =>
        legWP_ite (fun _ => hNone) fun _ => legWP_query .kemDecaps fun _ hdec =>
        legWP_caseOptV (fun _ => hNone) fun _ hss => ?_
      have hkem : msg0.hdr.kemCt.length = kyberCtLen := by
        have h0 := honest_kemDecaps hdec hss; simpa [Expr.eval, Env.get, preKeyMsgV] using h0
      refine legWP_letU fun _ => legWP_letE fun hstDec hhstDec =>
        legWP_query .x25519 fun _ _ => legWP_query .x25519 fun _ _ =>
        legWP_query .x25519 fun _ _ => legWP_letU fun _ =>
        legWP_query .x25519 fun _ _ => legWP_bindV_triv _ fun _ => ?_
      have hBaseD : CkBaseInv hstDec.1 := by rw [hhstDec]; exact ckBaseInv_ahsUpd _ _ _ _ _ _ (by simpa [Env.get] using hBase)
      (iterate 5 (apply legWP_letU; intro _))
      refine ⟨fun _ _ => legWP_triv_true _ _, ?_, fun m2 hm2 => ?_⟩
      · refine legWP_letas none rfl <| legWP_bindV_triv _ fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, (fun _ hs => by cases hs), ?_⟩
        rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD
      · simp only [eval_v_step, eval_v_refl] at hm2; have hmOK := hSh m2 hm2
        refine legWP_letas (some m2.1) rfl <| legWP_bindV_triv _ fun _ => legWP_letE fun fTag hft => ?_
        apply hSome; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]
        refine ⟨hkem, hBaseD, fun _ hs => ?_, ?_⟩
        · cases Option.some.inj hs; exact hmOK
        · rw [hft]; simp only [Expr.eval, eval_v_step, eval_v_refl, Env.get]; exact hBaseD

/-! ## §3. `Auth.mk`-Specific Finish & Post-Run `LegWPH` / `MkLegWP` Lemmas -/

theorem legWP_finishAuthRecvMkC {S : Setup} {K : ℕ} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (msg : Var Γ₁ preKeyMsgTy) (prep : Var Γ₂ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy)
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ)
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : (v msg).eval ρ = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hKem : msg0.hdr.kemCt.length = kyberCtLen)
    (hDk : DrKeyBytes32 (drKey.eval ρ)) (hRk : (rk1.eval ρ).length ≤ 32)
    (hCk : (ck1_1.eval ρ).length ≤ 32)
    (hBase : CkBaseInv ((v prep).eval ρ).2.2.2.2.2.2.2.2.1.1)
    (hTag : RecvTagInv ((v prep).eval ρ).2.2.2.2.2.2.2.2.2)
    {P : RSF.denote → Prop} (hOut : ∀ rsf : RSF.denote, RespFit q rsf.1 ∧ CkFhstInv rsf.2 → P rsf) :
    LegWPH (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks) ρ P := by
  unfold finishAuthRecvMkC
  set dkV := drKey.eval ρ; set rkV := rk1.eval ρ; set ckV := ck1_1.eval ρ
  set stV := ((v prep).eval ρ).2.2.2.2.2.2.2.2.1.1; set ftV := ((v prep).eval ρ).2.2.2.2.2.2.2.2.2
  refine legWP_letas (dkV, (rkV, (ckV, (rc'.eval ρ, (cache'.eval ρ, mks.eval ρ))))) rfl <|
    legWP_letas dkV rfl <| legWP_letas rkV rfl <| legWP_letas ckV rfl <|
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas stV rfl <| legWP_letas ftV rfl <| legWP_letU fun _ =>
    legWP_query (.aeadDec 8318 _ _) fun pt? hdec => legWP_letE fun resV hresV => ?_
  refine legWP_recvFinishTagRunC _ _ _ q (by simpa [Env.get] using hTag)
    (fun dk' rk' ck' pt' ro' rt' hsome => ?_) (fun out hout => hOut _ ⟨hout.1, hout.2⟩)
  simp only [eval_v_refl, Env.get] at hsome; rw [hresV] at hsome
  cases pt? with
  | none => simp [eCaseOpt, Expr.eval] at hsome
  | some pt =>
      have hpt : pt.length ≤ msg0.aeadCt.length := by
        have h0 := honest_aeadDec hdec rfl
        simpa only [Expr.eval, eval_pkmAeadCt, eval_v_step, eval_v_refl, hMsg, preKeyMsgV] using h0
      simp only [eCaseOpt, Expr.eval, eval_asRoCache, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get] at hsome
      cases hsome
      refine ⟨?_, hBase.ro_ok, hBase.root_ok⟩
      rcases hq with ⟨u, j, o, rfl⟩ | ⟨u, j, l, rfl⟩ <;> exact ⟨hKem, hDk.1, hDk.2.1, hDk.2.2, hRk, hCk, hpt⟩

set_option linter.unusedSimpArgs false in
theorem legWP_finishAuthSendMkHC {S : Setup} {K : ℕ} {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (sid : Expr pqxdhOps Δ sessionIdTy) (uE : Expr pqxdhOps Δ principalEntryTy)
    (pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy))) (isFresh : Expr pqxdhOps Δ .bool)
    (bu : Expr pqxdhOps Δ preKeyBundleTy)
    (m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
    (keys6 : Expr pqxdhOps Δ keys6Ty) (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Δ (B authMaxWireLen)) (msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen))
    (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] (ρ : Env Δ) (q : AuthQuery S)
    (hFhst : CkFhstInv ((v fhst).eval ρ)) (hSh : CkShadowInv ((v sh).eval ρ))
    (hq : (∃ u i bu', q = .sendOPK u i bu' (m01.eval ρ).1 (m01.eval ρ).2) ∨
          (∃ u i bu', q = .sendNoOPK u i bu' (m01.eval ρ).1 (m01.eval ρ).2))
    (hmEq : (m01.eval ρ).1.length = (m01.eval ρ).2.length)
    (hmpEq : (msgPlain.eval ρ).length = (m01.eval ρ).1.length)
    (hikA : (uE.eval ρ).2.1.length ≤ 32)
    (hekA : (keys6.eval ρ).2.1.length ≤ 32)
    (hkemCt : (keys6.eval ρ).2.2.2.1.length ≤ 1568)
    (hephA : (keys6.eval ρ).2.2.2.2.2.length ≤ 32)
    (hpqMsg : (pqMsg.eval ρ).length ≤ 8192)
    (hdk : DrKeyBytes32 (drKey.eval ρ))
    (hrk : (rk1.eval ρ).length ≤ 32) (hck : (ck1_1.eval ρ).length ≤ 32)
    {P : (RSF.denote × idealShadowTy.denote) → Prop}
    (hOut : ∀ out, RespFit q out.1.1 ∧ CkFhstInv out.1.2 ∧ CkShadowInv out.2 → P out) :
    LegWPH (finishAuthSendMkHC S K fhst sh sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1
      spqrSalt? pqMsg msgPlain mks) ρ P := by
  unfold finishAuthSendMkHC
  set fh0 := (v fhst).eval ρ; set uEV := uE.eval ρ; set m01V := m01.eval ρ
  set k6V := keys6.eval ρ; set dkV := drKey.eval ρ; set rkV := rk1.eval ρ
  set ckV := ck1_1.eval ρ; set pqV := pqMsg.eval ρ; set mpV := msgPlain.eval ρ
  refine legWP_letas (sid.eval ρ, (uEV, (pp.eval ρ, (isFresh.eval ρ, (bu.eval ρ, (m01V,
      (k6V, (dkV, (rkV, (mkSeed.eval ρ, (ckV, (spqrSalt?.eval ρ, (pqV, (mpV, mks.eval ρ)))))))))))))) rfl <|
    legWP_letas fh0.1 (by simp [fh0]) <| legWP_letas fh0.1.1 (by simp [Env.get]) <|
    legWP_letU fun _ => legWP_letas uEV (by simp [Expr.eval, Env.get]) <|
    legWP_letU fun _ => legWP_letU fun _ => legWP_letU fun _ =>
    legWP_letas m01V (by simp [Expr.eval, Env.get]) <| legWP_letas k6V (by simp [Expr.eval, Env.get]) <|
    legWP_letas dkV (by simp [Expr.eval, Env.get]) <| legWP_letas rkV (by simp [Expr.eval, Env.get]) <|
    legWP_letU fun _ => legWP_letas ckV (by simp [Expr.eval, Env.get]) <|
    legWP_letU fun _ => legWP_letas pqV (by simp [Expr.eval, Env.get]) <|
    legWP_letas mpV (by simp [Expr.eval, Env.get]) <| legWP_letU fun _ =>
    legWP_letU fun _ => legWP_letU fun _ =>
    legWP_query (.aeadEnc 8318 _ _) fun aeadCt hct => ?_
  have hctLe : aeadCt.length ≤ m01V.1.length + 24 := by
    have hc0 := honest_aeadEnc hct; simpa [Expr.eval, Env.get, hmpEq] using hc0
  exact legWP_finishAuthHybridSendHC _ _ _ _ q (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh)
    (by simp only [Expr.eval, eval_asRoCache, eval_asRootRoCache, eval_v_step, eval_v_refl, Env.get]
        exact ⟨hq, hmEq, hikA, hekA, hkemCt, hephA, hpqMsg, hctLe, hdk, hrk, hck, hFhst.ro_ok, hFhst.root_ok⟩)
    fun out hout => hOut _ ⟨hout.1, hout.2.1, hout.2.2⟩

@[expose] def MkSendContOK {S : Setup} (q : AuthQuery S) (sc : prfMkSendContTy.denote) : Prop :=
  let fhst := sc.2.2.1
  let uE := sc.2.2.2.2.1
  let m01 := sc.2.2.2.2.2.2.2.2.1
  let keys6 := sc.2.2.2.2.2.2.2.2.2.1
  let drKey := sc.2.2.2.2.2.2.2.2.2.2.1
  let rk1 := sc.2.2.2.2.2.2.2.2.2.2.2.1
  let ck1_1 := sc.2.2.2.2.2.2.2.2.2.2.2.2.1
  let pqMsg := sc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let msgPlain := sc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  CkFhstInv fhst ∧
  ((∃ u i bu', q = .sendOPK u i bu' m01.1 m01.2) ∨ (∃ u i bu', q = .sendNoOPK u i bu' m01.1 m01.2)) ∧
  m01.1.length = m01.2.length ∧ msgPlain.length = m01.1.length ∧
  uE.2.1.length ≤ 32 ∧ keys6.2.1.length ≤ 32 ∧ keys6.2.2.2.1.length ≤ 1568 ∧
  keys6.2.2.2.2.2.length ≤ 32 ∧ pqMsg.length ≤ 8192 ∧
  DrKeyBytes32 drKey ∧ rk1.length ≤ 32 ∧ ck1_1.length ≤ 32

@[expose] def MkRecvContOK {S : Setup} (q : AuthQuery S) (rc : prfMkRecvContTy.denote) : Prop :=
  let msg := rc.2.2.2.1
  let prep := rc.2.2.2.2.1
  let drKey := rc.2.2.2.2.2.1
  let rk1 := rc.2.2.2.2.2.2.1
  let ck1_1 := rc.2.2.2.2.2.2.2.1
  ∃ msg0 : PreKeyMsg, msg = preKeyMsgV msg0 ∧
    ((∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0)) ∧
    msg0.hdr.kemCt.length = kyberCtLen ∧
    DrKeyBytes32 drKey ∧ rk1.length ≤ 32 ∧ ck1_1.length ≤ 32 ∧
    CkBaseInv prep.2.2.2.2.2.2.2.2.1.1 ∧
    RecvTagInv prep.2.2.2.2.2.2.2.2.2

@[expose] def MkPreOK {S : Setup} (q : AuthQuery S) : prfMkStepPreTy.denote → Prop
  | .inl (resp, core) => RespFit q resp ∧ CkFhstInv core.2.2.2
  | .inr (_, .inl sc) => MkSendContOK q sc
  | .inr (_, .inr rc) => MkRecvContOK q rc

theorem legWP_finishRecvUnmatchedMkPreC {S : Setup} {K : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy) (prep : Var Γ₃ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rSlot rc' : Expr pqxdhOps Δ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ)
    (q : AuthQuery S) (msg0 : PreKeyMsg) (hMsg : (v msg).eval ρ = preKeyMsgV msg0)
    (hq : (∃ u j o, q = .recvOPK u j o msg0) ∨ (∃ u j l, q = .recvNoOPK u j l msg0))
    (hKem : msg0.hdr.kemCt.length = kyberCtLen)
    (hDk : DrKeyBytes32 (drKey.eval ρ)) (hRk : (rk1.eval ρ).length ≤ 32)
    (hBase : CkBaseInv ((v prep).eval ρ).2.2.2.2.2.2.2.2.1.1)
    (hTag : RecvTagInv ((v prep).eval ρ).2.2.2.2.2.2.2.2.2) :
    LegWPH (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc') ρ (MkPreOK q) := by
  unfold finishRecvUnmatchedMkPreC
  set dkV := drKey.eval ρ; set rkV := rk1.eval ρ
  refine legWP_letas (dkV, (rkV, (spqrSalt?.eval ρ, (rSlot.eval ρ, rc'.eval ρ)))) rfl <|
    legWP_letas dkV rfl <| legWP_letas rkV rfl <|
    (by
      iterate 8 (apply legWP_letU; intro _)
      refine legWP_ite (fun _ => ?_) (fun _ => ?_)
      · refine legWP_sample fun ck1_1 hck => legWP_ite (fun _ => ?_) (fun _ => ?_)
        · exact ⟨msg0, by simpa [Expr.eval, Env.get] using hMsg, hq, hKem, hDk, hRk, hck.le,
            by simpa [Expr.eval, Env.get] using hBase, by simpa [Expr.eval, Env.get] using hTag⟩
        · exact legWP_sample fun _ _ => legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0
            (by simpa [Env.get] using hMsg) hq hKem (by simpa [Env.get] using hDk)
            (by simpa [Env.get] using hRk) (by simpa [Env.get] using hck.le)
            (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
            fun res hres => ⟨hres.1, hres.2⟩
      · refine legWP_ite (fun _ => ?_) (fun _ => ?_)
        · exact legWP_sample fun ck1_1 hck => legWP_sample fun _ _ =>
            legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0
              (by simpa [Env.get] using hMsg) hq hKem (by simpa [Env.get] using hDk)
              (by simpa [Env.get] using hRk) (by simpa [Env.get] using hck.le)
              (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
              fun res hres => ⟨hres.1, hres.2⟩
        · exact legWP_sample fun _ _ => legWP_sample fun ck1_1 hck =>
            legWP_query (.deriveMsgKeys 32) fun _ _ =>
              legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0
                (by simpa [Env.get] using hMsg) hq hKem (by simpa [Env.get] using hDk)
                (by simpa [Env.get] using hRk) (by simpa [Env.get] using hck.le)
                (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
                fun res hres => ⟨hres.1, hres.2⟩)

set_option linter.unusedSimpArgs false in
theorem legWP_prfMkStepPostHC {S : Setup} {K : ℕ} {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (cont : Var Γ₁ prfMkChalContTy) (mk : Var Γ₂ msgKeysTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] (ρ : Env Δ) (q : AuthQuery S)
    (hCont : match (v cont).eval ρ with
      | .inl sc => MkSendContOK q sc
      | .inr rc => MkRecvContOK q rc)
    (hSh : CkShadowInv ((v sh).eval ρ)) :
    LegWPH (prfMkStepPostHC S K cont mk sh) ρ
      (fun post => RespFit q post.1.1 ∧ CkFhstInv post.1.2.2.2.2 ∧ CkShadowInv post.2) := by
  unfold prfMkStepPostHC
  refine legWP_caseSumV (fun sc hsc => ?_) (fun rc hrc => ?_)
  · rw [hsc] at hCont
    rcases sc with ⟨secb, idx, fhst, sid, uE, pp, isFresh, bu, m01, keys6, drKey, rk1, ck1_1,
      spqrSalt?, pqMsg, msgPlain⟩
    obtain ⟨hFhst, hq, hmEq, hmpEq, hikA, hekA, hkemCt, hephA, hpqMsg, hdk, hrk, hck⟩ := hCont
    refine legWP_letas secb rfl <| legWP_letas idx (by simp [Expr.eval, Env.get]) <|
      legWP_letas fhst (by simp [Expr.eval, Env.get]) <| legWP_letas sid (by simp [Expr.eval, Env.get]) <|
      legWP_letas uE (by simp [Expr.eval, Env.get]) <| legWP_letas pp (by simp [Expr.eval, Env.get]) <|
      legWP_letas isFresh (by simp [Expr.eval, Env.get]) <| legWP_letas bu (by simp [Expr.eval, Env.get]) <|
      legWP_letas m01 (by simp [Expr.eval, Env.get]) <| legWP_letas keys6 (by simp [Expr.eval, Env.get]) <|
      legWP_letas drKey (by simp [Expr.eval, Env.get]) <| legWP_letas rk1 (by simp [Expr.eval, Env.get]) <|
      legWP_letas ck1_1 (by simp [Expr.eval, Env.get]) <| legWP_letas spqrSalt? (by simp [Expr.eval, Env.get]) <|
      legWP_letas pqMsg (by simp [Expr.eval, Env.get]) <| legWP_letas msgPlain (by simp [Expr.eval, Env.get]) ?_
    exact legWP_finishAuthSendMkHC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q
      (by simpa [Env.get] using hFhst) (by simpa [Env.get] using hSh)
      (by simpa [Expr.eval, Env.get] using hq) (by simpa [Expr.eval, Env.get] using hmEq)
      (by simpa [Expr.eval, Env.get] using hmpEq) (by simpa [Expr.eval, Env.get] using hikA)
      (by simpa [Expr.eval, Env.get] using hekA) (by simpa [Expr.eval, Env.get] using hkemCt)
      (by simpa [Expr.eval, Env.get] using hephA) (by simpa [Expr.eval, Env.get] using hpqMsg)
      (by simpa [Expr.eval, Env.get] using hdk) (by simpa [Expr.eval, Env.get] using hrk)
      (by simpa [Expr.eval, Env.get] using hck)
      fun res hres => ⟨hres.1, hres.2.1, hres.2.2⟩
  · rw [hrc] at hCont
    rcases rc with ⟨secb, idx, sentChal, msg, prep, drKey, rk1, ck1_1, rc', cache, ss', ci?⟩
    obtain ⟨msg0, hMsg, hq, hKem, hDk, hRk, hCk, hBase, hTag⟩ := hCont
    refine legWP_letas secb rfl <| legWP_letas idx (by simp [Expr.eval, Env.get]) <|
      legWP_letas sentChal (by simp [Expr.eval, Env.get]) <| legWP_letas msg (by simp [Expr.eval, Env.get]) <|
      legWP_letas prep (by simp [Expr.eval, Env.get]) <| legWP_letas drKey (by simp [Expr.eval, Env.get]) <|
      legWP_letas rk1 (by simp [Expr.eval, Env.get]) <| legWP_letas ck1_1 (by simp [Expr.eval, Env.get]) <|
      legWP_letas rc' (by simp [Expr.eval, Env.get]) <| legWP_letas cache (by simp [Expr.eval, Env.get]) <|
      legWP_letas ss' (by simp [Expr.eval, Env.get]) <| legWP_letas ci? (by simp [Expr.eval, Env.get]) <|
      legWP_letU fun _ => ?_
    exact legWP_finishAuthRecvMkC _ _ _ _ _ _ _ _ _ q msg0
      (by simpa [Env.get] using hMsg) hq hKem (by simpa [Env.get] using hDk)
      (by simpa [Env.get] using hRk) (by simpa [Env.get] using hCk)
      (by simpa [Env.get] using hBase) (by simpa [Env.get] using hTag)
      fun res hres => ⟨hres.1, hres.2, by simpa [Expr.eval, Env.get] using hSh⟩

theorem mkLegWP_mkPostRunC {S : Setup} {K_on : ℕ} {Δ : List (Ty pqSig)}
    (bud : Var Δ .nat) (core : Var Δ prfMkCoreTy) (pre : Var Δ prfMkStepPreTy) (sh : Var Δ idealShadowTy)
    (ρ : Env Δ) (q : AuthQuery S)
    (hCore : CkFhstInv ((v core).eval ρ).2.2.2)
    (hPre : MkPreOK q ((v pre).eval ρ))
    (hSh : CkShadowInv ((v sh).eval ρ)) :
    MkLegWP (pullMkAns HonestMkAns) (pullMkDom (fun _ _ => True))
      (mkPostRunC S K_on bud core pre sh) ρ
      (fun rs => RespFit q rs.1.1 ∧ CkFhstInv rs.1.2.2.2.2.2 ∧ CkShadowInv rs.2) := by
  rw [pullMkDom_true]
  dsimp only [mkPostRunC, caseSumV, MkLegWP]
  cases hp : (v pre).eval ρ with
  | inl d =>
      rw [hp] at hPre
      exact ⟨hPre.1, hPre.2, hSh⟩
  | inr req =>
      rw [hp] at hPre
      dsimp only [MkLegWP]
      split_ifs with hbud
      · exact ⟨trivial, hCore, hSh⟩
      · dsimp only [letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
          bindV, queryDeriveMk, MkLegWP]
        refine ⟨trivial, fun mk _ => ?_⟩
        refine MkLegWP.mono (liftPrimComp (prfMkStepPostHC S K_on _ _ _))
          (P := fun post => RespFit q post.1.1 ∧ CkFhstInv post.1.2.2.2.2 ∧ CkShadowInv post.2)
          (fun post hpost => ⟨hpost.1, hpost.2.1, hpost.2.2⟩)
          (mkLegWP_liftPrimComp _ _ _ ?_)
        exact legWP_prfMkStepPostHC _ _ _ _ q
          (by rcases req with ⟨_, _ | _⟩ <;> exact hPre)
          hSh

end HonestStateAndWP

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimHonestBase
