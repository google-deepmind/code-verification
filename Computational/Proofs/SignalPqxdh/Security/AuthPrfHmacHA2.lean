/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHA2Base -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops4to5M1
import VCVio.EvalDist.Monad.Basic

/-!
# PQXDH authentication: hybrid (A0) under semantic MAC-input discipline

Proves that `aeadMuIntReductionAuth` satisfies semantic MAC-input discipline (`MacInputDisciplined'`)
over `goodFirstMsgAD`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh

/-! ## The reduction is disciplined -/

section Reduction

variable (P : Primitives)

@[expose] def PrinInv {S : Setup} (hst : AuthHybridStateFixed S) : Prop :=
  ∀ e ∈ hst.toAuthHybridState.base.principals, ∃ sk, e.2.ikAPk = P.x25519Base sk

theorem pw_prepAuthIntSendPrim (hP : WellFormedPrimitivesδ P)
    (hLaw : ∀ p e, P.pow8 p = P.pow8 (P.x25519Base e) → p.length = 32)
    (S : Setup) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) (hInv : PrinInv P hst) :
    PW P (prepAuthIntSendPrim S sid u bundle m0 m1 hst)
      (fun r => ∀ p, r = some p → p.isIdealSend = true → goodFirstMsgAD p.ad = true) := by
  unfold prepAuthIntSendPrim; dsimp only
  refine pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp)) fun _ =>
    pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp)) fun _ => ?_
  split
  · rename_i uEntry hu
    have hA : uEntry.ikAPk.length = 32 := by
      obtain ⟨sk, hsk⟩ := hInv _ (List.mem_of_find?_eq_some hu); rw [hsk]; exact hP.x25519Base_len sk
    refine pw_bind P _ _ _ _ (pw_findHonestPrincipalPrim P S _ bundle.ikB) fun peer hpeer => ?_
    have hB : peer.isSome = true → bundle.ikB.length = 32 := fun h => by
      obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 h; obtain ⟨hm, hpw⟩ := hpeer a rfl; obtain ⟨sk, hsk⟩ := hInv a hm
      exact hLaw _ sk (hsk ▸ hpw)
    repeat' (first
      | ((with_reducible refine pw_pure P _ _ ?_); simp; done)
      | ((with_reducible refine pw_pure P _ _ ?_); intro p hp hI; cases hp
         exact goodFirstMsgAD_of _ _ _ _ hA (hB (by revert hI; cases peer <;> simp)) (hP.x25519Base_len _))
      | with_reducible refine pw_ite P _ _ _ _ (fun _ => ?_) (fun _ => ?_)
      | (with_reducible refine pw_primQ_bind P _ _ _ ?_)
      | with_reducible refine pw_bind_any P _ _ _ (fun _ => ?_)
      | split)
  · exact pw_pure P _ _ (by simp)

def RecvPrepOK {S : Setup} (hst : AuthHybridStateFixed S) (msg : PreKeyMsg)
    (r : Option (AuthIntRecvPrep S)) : Prop :=
  ∀ prep, r = some prep →
    (∃ sk, prep.kEntry.ikAPk = P.x25519Base sk) ∧ msg.hdr.ikAPk.length = 32 ∧ msg.ephAPk.length = 32 ∧
      ∀ res?, (prep.finish res?).2.base.principals = hst.toAuthHybridState.base.principals

theorem pw_finishPrepareAuthRecvPrim (S : Setup) (kVal jVal : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkSk? opkPk? : Option Bytes)
    (mkFinish : List (Nat × UInt32 × UInt32 × Bytes) → Bool → AuthHybridState S →
      Option (DRKey × Bytes × Bytes × Bytes × List (Bytes × DRKey) ×
        List ((Bytes × Bytes) × (Bytes × Bytes))) → AuthResponse × AuthHybridState S)
    (msg : PreKeyMsg) (hst : AuthHybridState S) (R : AuthIntRecvPrep S → Prop)
    (hR : ∀ prep : AuthIntRecvPrep S, prep.kEntry = kEntry → prep.hstDec.base = hst.base →
      (∃ (u : List (Nat × UInt32 × UInt32 × Bytes)) (b : Bool), prep.finish = mkFinish u b prep.hstDec) → R prep) :
    PW P (finishPrepareAuthRecvPrim S kVal jVal kEntry bEntry opkSk? opkPk? mkFinish msg hst)
      (fun r => ∀ prep, r = some prep → R prep) := by
  unfold finishPrepareAuthRecvPrim; dsimp only
  repeat' (first
      | ((with_reducible refine pw_pure P _ _ ?_); simp; done)
      | ((with_reducible refine pw_pure P _ _ ?_); intro p hp; cases hp; exact hR _ rfl rfl ⟨_, _, rfl⟩)
      | with_reducible refine pw_ite P _ _ _ _ (fun _ => ?_) (fun _ => ?_)
      | (with_reducible refine pw_primQ_bind P _ _ _ ?_)
      | with_reducible refine pw_bind_any P _ _ _ (fun _ => ?_)
      | split)

theorem finishErasedRecvOPK_principals {S : Setup} (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk) (u : List (Nat × KeyId × KeyId × Bytes)) (b : Bool) (h : AuthHybridState S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes × List (Bytes × DRKey) × List ((Bytes × Bytes) × (Bytes × Bytes)))) :
    (finishErasedRecvOPK k j o u b h res?).2.base.principals = h.base.principals := by
  unfold finishErasedRecvOPK; rcases res? with _ | ⟨_, _, _, _, _, _⟩ <;> [rfl; (dsimp only; split_ifs <;> rfl)]

theorem finishErasedRecvNoOPK_principals {S : Setup} (k : Fin S.N_id) (j : Fin S.N_recv)
    (l : Fin S.N_no_opk) (u : List (Nat × KeyId × KeyId × Bytes)) (b : Bool) (h : AuthHybridState S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes × List (Bytes × DRKey) × List ((Bytes × Bytes) × (Bytes × Bytes)))) :
    (finishErasedRecvNoOPK k j l u b h res?).2.base.principals = h.base.principals := by
  unfold finishErasedRecvNoOPK; rcases res? with _ | ⟨_, _, _, _, _, _⟩ <;> [rfl; (dsimp only; split_ifs <;> rfl)]

theorem pw_prepareAuthRecvOPKPrim (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv)
    (o : Fin S.N_opk) (msg : PreKeyMsg) (hst : AuthHybridStateFixed S) (hInv : PrinInv P hst) :
    PW P (prepareAuthRecvOPKPrim S k j o msg hst.toAuthHybridState) (RecvPrepOK P hst msg) := by
  unfold prepareAuthRecvOPKPrim; dsimp only
  refine pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp [RecvPrepOK])) fun hc => ?_
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
  refine pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp [RecvPrepOK])) fun _ =>
    pw_bind_any P _ _ _ fun _ => pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp [RecvPrepOK])) fun _ => ?_
  split
  · rename_i kE _ _ hk _ _
    refine pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp [RecvPrepOK])) fun _ =>
      pw_finishPrepareAuthRecvPrim P S _ _ _ _ _ _ _ msg _ _ fun prep hk' hb ⟨_, _, hf⟩ =>
        ⟨hk' ▸ hInv _ (List.mem_of_find?_eq_some hk), hc.1.1.2, hc.2,
            fun _ => by rw [hf, finishErasedRecvOPK_principals, hb]⟩
  · exact pw_pure P _ _ (by simp [RecvPrepOK])

theorem pw_prepareAuthRecvNoOPKPrim (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv)
    (l : Fin S.N_no_opk) (msg : PreKeyMsg) (hst : AuthHybridStateFixed S) (hInv : PrinInv P hst) :
    PW P (prepareAuthRecvNoOPKPrim S k j l msg hst.toAuthHybridState) (RecvPrepOK P hst msg) := by
  unfold prepareAuthRecvNoOPKPrim; dsimp only
  refine pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp [RecvPrepOK])) fun hc => ?_
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hc
  refine pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp [RecvPrepOK])) fun _ =>
    pw_bind_any P _ _ _ fun _ => pw_ite P _ _ _ _ (fun _ => pw_pure P _ _ (by simp [RecvPrepOK])) fun _ => ?_
  split
  · rename_i kE _ hk _
    exact pw_finishPrepareAuthRecvPrim P S _ _ _ _ _ _ _ msg _ _ fun prep hk' hb ⟨_, _, hf⟩ =>
      ⟨hk' ▸ hInv _ (List.mem_of_find?_eq_some hk), hc.1.1.2, hc.2,
          fun _ => by rw [hf, finishErasedRecvNoOPK_principals, hb]⟩
  · exact pw_pure P _ _ (by simp [RecvPrepOK])

theorem pw_stepAuthOtherPrim (S : Setup) (q : AuthQuery S) (hst : AuthHybridStateFixed S) (hInv : PrinInv P hst) :
    PW P (stepAuthOtherPrim true S q hst) (fun p => PrinInv P p.2) := by
  unfold stepAuthOtherPrim; dsimp only; cases q
  all_goals
    repeat' (first
      | ((with_reducible refine pw_pure P _ _ ?_); exact hInv)
      | (with_reducible refine pw_pure P _ _ ?_)
      | with_reducible refine pw_ite P _ _ _ _ (fun _ => ?_) (fun _ => ?_)
      | (with_reducible refine pw_primQ_bind P _ _ _ ?_)
      | with_reducible refine pw_bind_any P _ _ _ (fun _ => ?_)
      | split)
  all_goals
    intro e he; simp only [List.mem_cons, List.mem_map] at he
    first
      | (rcases he with rfl | he; exact ⟨_, rfl⟩; exact hInv e he)
      | (obtain ⟨e0, he0, rfl⟩ := he; obtain ⟨sk, hsk⟩ := hInv e0 he0; exact ⟨sk, by split_ifs <;> exact hsk⟩)

theorem muOK_finishAuthRecvScheduleMuPrim {S : Setup} (kEntry : PrincipalEntry) (msg : PreKeyMsg)
    (recvCount : Nat) (mkSaltCache : AuthMkSaltCache S) (sp : AuthIntRecvSchedPrep S)
    (hg : goodFirstMsgAD (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) = true) :
    MuOK P (finishAuthRecvScheduleMuPrim kEntry msg recvCount mkSaltCache sp) (fun _ => True) := by
  unfold finishAuthRecvScheduleMuPrim; dsimp only
  repeat' (first
    | ((with_reducible refine muOK_pure P _ _ ?_); trivial)
    | with_reducible refine muOK_ite P _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine muOK_bind_any P _ _ _ (muOK_tryForgeMuQ P _ _ _ hg) (fun _ => ?_)
    | with_reducible refine muOK_bind_any P _ _ _ (muOK_primMuQ P _) (fun _ => ?_)
    | split)

theorem muOK_evalAuthRecvScheduleMuPrim (S : Setup)
    (hstDec : AuthHybridState S) (recvCount : Nat) (mkSaltCache : AuthMkSaltCache S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg)
    (hg : goodFirstMsgAD (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) = true) :
    MuOK P (evalAuthRecvScheduleMuPrim S hstDec recvCount mkSaltCache kEntry bEntry opkPk? secrets msg) (fun _ => True) := by
  unfold evalAuthRecvScheduleMuPrim
  refine muOK_bind_any P _ _ _ (muOK_embedPrimMu P _ _ (fun _ _ => trivial)) fun _ => ?_
  split
  · exact muOK_finishAuthRecvScheduleMuPrim P _ _ _ _ _ hg
  · exact muOK_pure P _ _ trivial

theorem muOK_runAuthSendMuPrim (hP : WellFormedPrimitivesδ P)
    (hLaw : ∀ p e, P.pow8 p = P.pow8 (P.x25519Base e) → p.length = 32)
    (S : Setup) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) (hInv : PrinInv P hst) :
    MuOK P (runAuthSendMuPrim S sid u bundle m0 m1 hst) (fun p => PrinInv P p.2) := by
  unfold runAuthSendMuPrim
  refine muOK_bind P _ _ _ _ (muOK_embedPrimMu P _ _
      (pw_prepAuthIntSendPrim P hP hLaw S sid u bundle m0 m1 hst hInv)) fun r hr => ?_
  split
  · rename_i p
    refine muOK_bind_any P _ _ _ (muOK_ite P _ _ _ _
      (fun hI => muOK_bind_any P _ _ _ (muOK_encOnceMuQ P _ _ _ (hr p rfl hI)) fun _ => muOK_pure P _ _ trivial)
      (fun _ => muOK_bind_any P _ _ _ (muOK_primMuQ P _) fun _ => muOK_bind_any P _ _ _
          (muOK_primMuQ P _) fun _ => muOK_pure P _ _ trivial))
      fun _ => muOK_pure P _ _ hInv
  · exact muOK_pure P _ _ hInv

theorem muOK_recv (S : Setup) (msg : PreKeyMsg) (hst : AuthHybridStateFixed S)
    (hInv : PrinInv P hst) (prepC : OracleComp PrimBaseSpec (Option (AuthIntRecvPrep S)))
    (hprep : PW P prepC (RecvPrepOK P hst msg)) (hP : WellFormedPrimitivesδ P) :
    MuOK P (do
      let some prep ← embedPrimMu prepC
        | return (AuthResponse.noneResp, { hst with recvCount := hst.recvCount + 1 })
      let (res?, mkSaltCache') ←
        evalAuthRecvScheduleMuPrim S prep.hstDec
          hst.recvCount hst.mkSaltCache prep.kEntry prep.bEntry prep.opkPk? prep.secrets msg
      let (resp, hst') := prep.finish res?
      return (resp, ({
        toAuthHybridState := hst', recvCount := hst.recvCount + 1, mkSaltCache := mkSaltCache' } :
          AuthHybridStateFixed S))) (fun p => PrinInv P p.2) := by
  refine muOK_bind P _ _ _ _ (muOK_embedPrimMu P _ _ hprep) fun _ hr => ?_
  split
  · rename_i prep
    obtain ⟨⟨sk, hsk⟩, hA, hE, hfin⟩ := hr prep rfl
    have hg := goodFirstMsgAD_of msg.hdr.ikAPk prep.kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
      hA (by rw [hsk]; exact hP.x25519Base_len sk) hE
    refine muOK_bind_any P _ _ _ (muOK_evalAuthRecvScheduleMuPrim P _ _ _ _ _ _ _ _ _ hg) fun ⟨res?, _⟩ =>
      muOK_pure P _ _ fun e he => hInv e (by simpa [hfin res?] using he)
  · exact muOK_pure P _ _ hInv

theorem muOK_stepAuthMuPrim (hP : WellFormedPrimitivesδ P)
    (hLaw : ∀ p e, P.pow8 p = P.pow8 (P.x25519Base e) → p.length = 32)
    (S : Setup) (q : AuthQuery S) (hst : AuthHybridStateFixed S) (hInv : PrinInv P hst) :
    MuOK P (stepAuthMuPrim S q hst) (fun p => PrinInv P p.2) := by
  unfold stepAuthMuPrim; split
  · exact muOK_ite P _ _ _ _ (fun _ => muOK_pure P _ _ hInv) fun _ => muOK_runAuthSendMuPrim P hP hLaw S _ _ _ _ _ hst hInv
  · exact muOK_ite P _ _ _ _ (fun _ => muOK_pure P _ _ hInv) fun _ => muOK_runAuthSendMuPrim P hP hLaw S _ _ _ _ _ hst hInv
  · exact muOK_recv P S _ hst hInv _ (pw_prepareAuthRecvOPKPrim P S _ _ _ _ hst hInv) hP
  · exact muOK_recv P S _ hst hInv _ (pw_prepareAuthRecvNoOPKPrim P S _ _ _ _ hst hInv) hP
  · exact muOK_embedPrimMu P _ _ (pw_stepAuthOtherPrim P S _ hst hInv)

theorem muOK_runWithMuStep (hP : WellFormedPrimitivesδ P)
    (hLaw : ∀ p e, P.pow8 p = P.pow8 (P.x25519Base e) → p.length = 32)
    (S : Setup) {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ hst : AuthHybridStateFixed S, PrinInv P hst →
      MuOK P (runWithMuStep (stepAuthMuPrim S) oa hst) (fun _ => True) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; exact muOK_pure P _ _ trivial
  | query_bind t _ ih =>
    intro hst hInv; rcases t with _ | gq
    · rw [runWithMuStep_query_inl]
      exact muOK_bind_any P _ _ _ ⟨by simp [primDetImpl, badAdQuery], fun _ _ => trivial⟩ fun u => ih u hst hInv
    · rw [runWithMuStep_query_inr]
      exact muOK_bind P _ _ _ _ (muOK_stepAuthMuPrim P hP hLaw S gq hst hInv) fun p hp => ih p.1 p.2 hp

end Reduction

/-- The `Auth` multi-key INT-CTXT reduction is semantically MAC-input disciplined under `P`. -/
theorem aeadMuIntReductionAuth_disciplined (S : Setup) (P : Primitives)
    (hP : WellFormedPrimitivesδ P)
    (hLaw : ∀ p e, P.pow8 p = P.pow8 (P.x25519Base e) → p.length = 32)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    MacInputDisciplined' P goodFirstMsgAD (aeadMuIntReductionAuth S b A) := by
  unfold MacInputDisciplined' aeadMuIntReductionAuth aeadMuIntReductionAuthRun unifMu; dsimp only
  have hInv : ∀ secb : Bool, PrinInv P (AuthHybridStateFixed.empty S secb) := fun _ _ he => by
    simp [AuthHybridStateFixed.empty, AuthHybridState.empty, AuthState.empty] at he
  exact (muOK_bind_any P _ _ (fun _ => True) (muOK_embedPrimMu P _ (fun _ => True) fun _ _ => trivial) fun secb =>
    muOK_bind_any P _ _ (fun _ => True) (muOK_runWithMuStep P hP hLaw S _ _
        (hInv secb)) fun _ => muOK_pure P _ _ trivial).1

end SignalPqxdh.Security
