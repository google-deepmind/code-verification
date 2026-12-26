/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval -- proof-setup: allow-public-import
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers

/-! # FunVM KeyInd `Sig` Accept Finish Evaluation (`sigAcceptFinishFn`)
`EvalOk` and `SigVMStructInv`/`SigVMInv`/`SigRespUsedInv` preservation (`mOn → mOn + 1`)
for `sigAcceptFinishFn` (`idSigAcceptFinish`). -/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval

public section

open _root_.SignalPqxdh (Bytes DRKey DdhQuery HandshakeHdr KeyIndRespEntry
  KeyIndResponse OpkEntry PrimQuery PrincipalEntry QueryBudget SessionId Setup SigQuery
  SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal FVar OracleHandler
  evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idSampleDRKey96 optToFVal
  sampleDRKey96Cost sampleDRKey96Fn sampleDRKey96VM seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle primSigDdhInstalled_lookup)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId idFindPartner
  handshakeHdrToFVal keyIndRespToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  hdrBytesLe initSessToFVal opkEntryToFVal prinEntryToFVal respSessToFVal spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  eval_sampleDRKey96_ok primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields
  findPartnerSpec hasPartnerFields_init hasPartnerFields_resp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval (mkAcceptRespEntry
  opkOptToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigComputePos
  idSigFgPatchOnline idSigMapConsumeOpk idSigMkSecretPos sigAcceptFinishFn sigFProg
  sigFProg_primSigDdhInstalled)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigShadowInv
  SigVMInv SigVMState SigVMStructInv envAgrees_mkCalleeEnv evalOk_block evalOk_peel
  fgPatchEntryBytesLe fgPatchEntryToFVal fgPoSBytesLe fgPoSToFVal fgSessEntryToFVal
  le_maxB_of_le_2pow14 le_maxB_of_le_32 linLe_sound ls lv nat_le_ble roTreeValToFVal
  sigFProg_get_mapConsumeOpk sigFProg_get_revList sigVMStateToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_sigMapConsumeOpkFn
  fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitBulk ddhUnitHeap
  ddhUnitStep evalOk_seq_k fgMatchBulkCap_le_of_bytesLe sigComputePosSpec sigMkSecretPosSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval (sigFgPatchOnlineSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (eval_call_computePos_sig
  eval_call_fgPatchOnline_sig eval_call_findPartner_sig eval_call_mkSecretPos_sig)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigRoEval (evalOk_seq_pureStmt)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval (allKV_mono
  evalOk_with_support fgPatchOnline_ctr_ge)

/-! ## 1. Responder-Used Invariant & Pure Helpers (Zero `omega`) -/

/-- Side invariant: every responder session's ID is recorded in `usedRecvOPK` or
    `usedRecvNoOPK`, ensuring `Nodup` of `respSessions` IDs whenever `!hasTriple`. -/
@[expose] def SigRespUsedInv {S : Setup} (vs : SigVMState S) : Prop :=
  ∀ r ∈ vs.st.inner.fg.base.respSessions, match r.sid with
    | .recvOPK k j o => (k.val, j.val, o.val) ∈ vs.st.inner.fg.base.usedRecvOPK
    | .recvNoOPK k j l => (k.val, j.val, l.val) ∈ vs.st.inner.fg.base.usedRecvNoOPK
    | _ => False

theorem SigRespUsedInv.not_mem_respSessions_opk {S : Setup} {vs : SigVMState S}
    (hRU : SigRespUsedInv vs) {k : Fin S.N_id} {j : Fin S.N_recv} {o : Fin S.N_opk}
    (hNot : (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) :
    SessionId.recvOPK k j o ∉ vs.st.inner.fg.base.respSessions.map (·.sid) := by
  intro hMem; rcases List.mem_map.mp hMem with ⟨r, hrMem, hrSid⟩
  have h := hRU r hrMem; rw [hrSid] at h; exact hNot h

theorem SigRespUsedInv.not_mem_respSessions_noOpk {S : Setup} {vs : SigVMState S}
    (hRU : SigRespUsedInv vs) {k : Fin S.N_id} {j : Fin S.N_recv} {l : Fin S.N_no_opk}
    (hNot : (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK) :
    SessionId.recvNoOPK k j l ∉ vs.st.inner.fg.base.respSessions.map (·.sid) := by
  intro hMem; rcases List.mem_map.mp hMem with ⟨r, hrMem, hrSid⟩
  have h := hRU r hrMem; rw [hrSid] at h; exact hNot h

private theorem evalOk_seq_unit {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s1 s2 : FStmt} {env : FEnv} {α : Type}
    {m : OracleComp (unifSpec + W) α} {post1 : Unit → FEnv → FCost → Prop} {post : α → FEnv → FCost → Prop}
    (h1 : EvalOk oracleSem p fuel s1 env (pure ()) post1)
    (h2 : ∀ u e1 c1, post1 u e1 c1 → EvalOk oracleSem p fuel s2 e1 m (fun a e2 c2 => post a e2 (c1 + c2))) :
    EvalOk oracleSem p fuel (.seq s1 s2) env m post :=
  (evalOk_seq_k h1 h2).conseq (pure_bind () fun _ => m) (fun _ _ _ h => h)

private theorem bind_seq_4 {ι : Type} {W : OracleSpec ι} {α β γ δ ρ : Type}
    (m1 : OracleComp (unifSpec + W) α) (m2 : α → OracleComp (unifSpec + W) β)
    (m3 : α → β → OracleComp (unifSpec + W) γ) (m4 : α → β → γ → OracleComp (unifSpec + W) δ)
    (k : α → β → γ → δ → OracleComp (unifSpec + W) ρ) :
    ((m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => (fun d => (a, b, c, d)) <$> m4 a b c) >>=
      fun x => k x.1 x.2.1 x.2.2.1 x.2.2.2) =
    (m1 >>= fun a => m2 a >>= fun b => m3 a b >>= fun c => m4 a b c >>= fun d => k a b c d) := by
  simp only [bind_assoc, bind_map_left]

private theorem sigFProg_get_sampleDRKey96 (tO : Nat) (S : Setup) (b : QueryBudget) :
    (sigFProg tO S b)[cryptoBaseId + idSampleDRKey96]? = some sampleDRKey96Fn :=
  primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := idSampleDRKey96) (by decide)

private theorem eval_call_sampleDRKey96_sig {ι : Type} {W : OracleSpec ι}
    {oracleSem : OracleHandler W} (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (dst : FVar) (env : FEnv) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1) (.call dst (cryptoBaseId + idSampleDRKey96) []) env
      (sampleDRKey96VM (W := W)) (fun dk e' c => e' = Function.update env dst (drKeyToFVal dk) ∧
        dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧ c = { steps := 2 } + sampleDRKey96Cost) := by
  refine EvalOk.call (sigFProg_get_sampleDRKey96 tO S b) rfl ?_; simp only [List.map_nil, List.length_nil, Nat.zero_add]
  exact (eval_sampleDRKey96_ok (oracleSem := oracleSem) (sigFProg tO S b) fuel).conseq rfl
    (fun _ _ _ ⟨he0, hr, hc, hp, hcEq⟩ => ⟨by rw [he0], hr, hc, hp, by rw [hcEq]⟩)

/-! ## 2. Specifications (`sigAcceptPos4Spec`, `sigAcceptFinishSpec`) & Invariants -/

/-- Fourth DH `FgPoS` in `sigAcceptFinishSpec`: secret position from `dh4Check` iff `isOpk`. -/
@[expose] def sigAcceptPos4Spec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (isOpk : Bool) (dh4Check : Bytes) : OracleComp (unifSpec + W) (Option FgPoS) :=
  if isOpk then some <$> sigMkSecretPosSpec emitPrim dh4Check else pure none

/-- State after `sigAcceptFinishFn` commits `fgPatch`, OPK/replay/seenKyber, and `rFin`. -/
@[expose] def mkSigAcceptState {S : Setup} (vs : SigVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (hdr : HandshakeHdr)
    (fgL' : List FgPatchEntry) (fgSess' : List (Nat × FgPatchEntry)) (fgCtr' : Nat)
    (rFin : KeyIndRespEntry S) : SigVMState S :=
  let opkEntries' := if isOpk then
      vs.st.inner.fg.base.opkEntries.map fun e =>
        if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e
    else vs.st.inner.fg.base.opkEntries
  let usedOpk' := if isOpk then (k.val, j.val, thirdVal) :: vs.st.inner.fg.base.usedRecvOPK
    else vs.st.inner.fg.base.usedRecvOPK
  let usedNo' := if isOpk then vs.st.inner.fg.base.usedRecvNoOPK
    else (k.val, j.val, thirdVal) :: vs.st.inner.fg.base.usedRecvNoOPK
  let seen' := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: vs.st.inner.fg.base.seenKyberBaseKeys
  let base' := { vs.st.inner.fg.base with
    opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNo',
    seenKyberBaseKeys := seen', respSessions := rFin :: vs.st.inner.fg.base.respSessions }
  let fg' := { vs.st.inner.fg with base := base', fgL := fgL' }
  { st := { vs.st with inner := { vs.st.inner with fg := fg' } },
    roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' }

/-- Complete `FunVM` specification for `sigAcceptFinishFn` (`idSigAcceptFinish`). -/
@[expose] def sigAcceptFinishSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (sid : SessionId S) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (senderHonest : Bool) (dh4Check ss : Bytes) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) :=
  sigComputePosSpec emitPrim [] bEntry.spkSk hdr.ikAPk bEntry.spkPk >>= fun pos1 =>
  sigComputePosSpec emitPrim [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk >>= fun pos2 =>
  sigComputePosSpec emitPrim [] bEntry.spkSk hdr.ekAPk bEntry.spkPk >>= fun pos3 =>
  sigAcceptPos4Spec emitPrim isOpk dh4Check >>= fun pos4? =>
  sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss vs.st.inner.fg.fgL vs.fgSess vs.fgCtr >>= fun p =>
  let rInit := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest p.1 p.1
  findPartnerSpec emitPrim PartnerFields.ofInit vs.st.inner.fg.base.sessions (PartnerFields.ofResp rInit) >>= fun partner? =>
  (match partner? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
  let rFin := { rInit with drKeyRand := drKeyRand }
  pure (mkSigAcceptState vs isOpk k j thirdVal hdr p.2.1 p.2.2.1 p.2.2.2 rFin,
    if senderHonest then .acceptFreshResp else .drKeyResp p.1)

private theorem opk_map_fst {opks : List ((Nat × Nat × Nat) × OpkEntry)} {u j o : Nat} :
    (opks.map fun e => if e.1 == (u, j, o) then (e.1, { e.2 with consumed := true }) else e).map Prod.fst = opks.map Prod.fst := by
  induction opks with | nil => rfl | cons _ _ ih => simp only [List.map_cons, ih]; split <;> rfl

private theorem mkSigAcceptState_struct {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    (hSidInfo : (isOpk = true → ∃ (o : Fin S.N_opk) (_ : OpkEntry), thirdVal = o.val ∧ sid = .recvOPK k j o ∧ (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) ∧
      (isOpk = false → ∃ (l : Fin S.N_no_opk), thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧ (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK))
    {hdr : HandshakeHdr} {fgL' : List FgPatchEntry} {fgSess' : List (Nat × FgPatchEntry)} {fgCtr' : Nat}
    {rFin : KeyIndRespEntry S} (hrSid : rFin.sid = sid)
    (hSh' : SigShadowInv fgL' vs.st.inner.fg.rawRoCache vs.roTree fgSess' fgCtr')
    (hCtrGe : vs.fgCtr ≤ fgCtr') (hCtrLe : fgCtr' ≤ vs.fgCtr + 1) (hFgSessLen : fgSess'.length ≤ vs.fgSess.length + 1) :
    SigVMStructInv S (mOn + 1) mOff (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' rFin) ∧
    SigRespUsedInv (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' rFin) := by
  have h1 := hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff)
  have hNotResp : sid ∉ vs.st.inner.fg.base.respSessions.map (·.sid) := by
    cases isOpk with
    | true => rcases hSidInfo.1 rfl with ⟨o, _, _, rfl, hNot⟩; exact hRU.not_mem_respSessions_opk hNot
    | false => rcases hSidInfo.2 rfl with ⟨l, _, rfl, hNot⟩; exact hRU.not_mem_respSessions_noOpk hNot
  have hOpkNodup : ((if isOpk then vs.st.inner.fg.base.opkEntries.map (fun e => if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e)
      else vs.st.inner.fg.base.opkEntries).map Prod.fst).Nodup := by
    cases isOpk <;> simp only [↓reduceIte, Bool.false_eq_true, opk_map_fst, h1.opk_nodup]
  have hOpkLt : ∀ e ∈ (if isOpk then vs.st.inner.fg.base.opkEntries.map (fun e => if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e)
      else vs.st.inner.fg.base.opkEntries), e.1.1 < S.N_id ∧ e.1.2.1 < S.N_recv ∧ e.1.2.2 < S.N_opk := by
    cases isOpk with
    | false => exact h1.opk_lt
    | true => intro e he; simp only [↓reduceIte, List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩; split <;> exact h1.opk_lt a ha
  have hOpkLen : (if isOpk then vs.st.inner.fg.base.opkEntries.map (fun e => if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e)
      else vs.st.inner.fg.base.opkEntries).length ≤ mOn + 1 := by
    cases isOpk <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_map, h1.opk_len_on]
  have hUsedOpkLen : (if isOpk then (k.val, j.val, thirdVal) :: vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvOPK).length ≤ mOn + 1 := by
    cases isOpk with | true => exact Nat.succ_le_succ hSt.usedOpk_len | false => exact h1.usedOpk_len
  have hUsedOpkLt : ∀ t ∈ (if isOpk then (k.val, j.val, thirdVal) :: vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvOPK),
      t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk := by
    cases isOpk with
    | false => exact h1.usedOpk_lt
    | true => rcases hSidInfo.1 rfl with ⟨o, _, rfl, _, _⟩; intro t ht; simp only [↓reduceIte, List.mem_cons] at ht; rcases ht with rfl | ht; · exact ⟨k.isLt, j.isLt, o.isLt⟩
              exact h1.usedOpk_lt t ht
  have hUsedNoLen : (if isOpk then vs.st.inner.fg.base.usedRecvNoOPK else (k.val, j.val, thirdVal) :: vs.st.inner.fg.base.usedRecvNoOPK).length ≤ mOn + 1 := by
    cases isOpk with | true => exact h1.usedNoOpk_len | false => exact Nat.succ_le_succ hSt.usedNoOpk_len
  have hUsedNoLt : ∀ t ∈ (if isOpk then vs.st.inner.fg.base.usedRecvNoOPK else (k.val, j.val, thirdVal) :: vs.st.inner.fg.base.usedRecvNoOPK),
      t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk := by
    cases isOpk with
    | true => exact h1.usedNoOpk_lt
    | false => rcases hSidInfo.2 rfl with ⟨l, rfl, _, _⟩; intro t ht; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at ht; rcases ht with rfl | ht; · exact ⟨k.isLt, j.isLt, l.isLt⟩
               exact h1.usedNoOpk_lt t ht
  have hSeenLt : ∀ t ∈ (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: vs.st.inner.fg.base.seenKyberBaseKeys, t.1 < S.N_id := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · exact k.isLt
    · exact h1.seenKyber_lt t ht
  refine ⟨{ h1 with
    shadow := hSh'
    roVal_form := allKV_mono hSt.roVal_form (fun _ _ ⟨c, dk, hv, hc⟩ => ⟨c, dk, hv, Nat.le_trans hc hCtrGe⟩)
    fgCtr_le := Nat.le_trans hCtrLe (Nat.succ_le_succ hSt.fgCtr_le)
    fgSess_len := Nat.le_trans hFgSessLen (Nat.succ_le_succ hSt.fgSess_len)
    opk_nodup := hOpkNodup, opk_lt := hOpkLt, opk_len_on := hOpkLen
    resp_nodup := by dsimp only [mkSigAcceptState]; rw [List.map_cons, hrSid]; exact List.nodup_cons.mpr ⟨hNotResp, hSt.resp_nodup⟩
    resp_len_on := Nat.succ_le_succ hSt.resp_len_on
    usedOpk_len := hUsedOpkLen, usedOpk_lt := hUsedOpkLt, usedNoOpk_len := hUsedNoLen, usedNoOpk_lt := hUsedNoLt
    seenKyber_len := Nat.succ_le_succ hSt.seenKyber_len, seenKyber_lt := hSeenLt }, ?_⟩
  intro r hr; simp only [mkSigAcceptState, List.mem_cons] at hr ⊢
  rcases hr with rfl | hrOld
  · rw [hrSid]; cases isOpk with
    | true => rcases hSidInfo.1 rfl with ⟨o, _, rfl, rfl, _⟩; simp
    | false => rcases hSidInfo.2 rfl with ⟨l, rfl, rfl, _⟩; simp
  · have hOld := hRU r hrOld; cases hrS : r.sid <;> rw [hrS] at hOld
    · exact hOld
    · exact hOld
    · cases isOpk <;> simp [hOld]
    · cases isOpk <;> simp [hOld]

private theorem mkSigAcceptState_inv {S : Setup} {mOn mOff maxB : Nat} {vs : SigVMState S}
    (hInv : SigVMInv S mOn mOff maxB vs) (hRU : SigRespUsedInv vs)
    {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    (hSidInfo : (isOpk = true → ∃ (o : Fin S.N_opk) (_ : OpkEntry), thirdVal = o.val ∧ sid = .recvOPK k j o ∧ (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) ∧
      (isOpk = false → ∃ (l : Fin S.N_no_opk), thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧ (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK))
    {hdr : HandshakeHdr} (hHdr : hdrBytesLe maxB hdr)
    {fgL' : List FgPatchEntry} {fgSess' : List (Nat × FgPatchEntry)} {fgCtr' : Nat}
    {rFin : KeyIndRespEntry S} (hrSid : rFin.sid = sid)
    (hSh' : SigShadowInv fgL' vs.st.inner.fg.rawRoCache vs.roTree fgSess' fgCtr')
    (hCtrGe : vs.fgCtr ≤ fgCtr') (hCtrLe : fgCtr' ≤ vs.fgCtr + 1) (hFgSessLen : fgSess'.length ≤ vs.fgSess.length + 1)
    (hFgLBytes : ∀ e ∈ fgL', fgPatchEntryBytesLe maxB e)
    (hRespBytes : rFin.respIkPk.length ≤ maxB ∧ rFin.spkPk.length ≤ maxB ∧ (∀ pk, rFin.opkPk? = some pk → pk.length ≤ maxB) ∧ rFin.pqspkPk.length ≤ maxB ∧
      rFin.hdr.ikAPk.length ≤ maxB ∧ rFin.hdr.ekAPk.length ≤ maxB ∧ rFin.hdr.kemCt.length ≤ maxB ∧
      rFin.drKeyReal.rootKey.length ≤ maxB ∧ rFin.drKeyReal.chainKey.length ≤ maxB ∧ rFin.drKeyReal.pqrKey.length ≤ maxB ∧
      rFin.drKeyRand.rootKey.length ≤ maxB ∧ rFin.drKeyRand.chainKey.length ≤ maxB ∧ rFin.drKeyRand.pqrKey.length ≤ maxB) :
    SigVMInv S (mOn + 1) mOff maxB (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' rFin) := by
  have h1 := hInv.mono (Nat.le_succ mOn) (Nat.le_refl mOff)
  have hS := (mkSigAcceptState_struct hInv.toStruct hRU hSidInfo (hdr := hdr) hrSid hSh' hCtrGe hCtrLe hFgSessLen).1
  have hOpkBytes : ∀ e ∈ (if isOpk then vs.st.inner.fg.base.opkEntries.map (fun e => if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e)
      else vs.st.inner.fg.base.opkEntries), e.2.opkSk.length ≤ maxB ∧ e.2.opkPk.length ≤ maxB := by
    cases isOpk with | false => exact h1.opk_bytes | true => intro e he; simp only [↓reduceIte, List.mem_map] at he; rcases he with ⟨a, ha, rfl⟩; split <;> exact h1.opk_bytes a ha
  have hRespB : ∀ r ∈ rFin :: vs.st.inner.fg.base.respSessions,
      r.respIkPk.length ≤ maxB ∧ r.spkPk.length ≤ maxB ∧ (∀ pk, r.opkPk? = some pk → pk.length ≤ maxB) ∧ r.pqspkPk.length ≤ maxB ∧
      r.hdr.ikAPk.length ≤ maxB ∧ r.hdr.ekAPk.length ≤ maxB ∧ r.hdr.kemCt.length ≤ maxB ∧
      r.drKeyReal.rootKey.length ≤ maxB ∧ r.drKeyReal.chainKey.length ≤ maxB ∧ r.drKeyReal.pqrKey.length ≤ maxB ∧
      r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB := by
    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
    · exact hRespBytes
    · exact h1.resp_bytes r hr
  have hSeenLt : ∀ t ∈ (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: vs.st.inner.fg.base.seenKyberBaseKeys, t.1 < S.N_id ∧ t.2.2.2.length ≤ maxB := by
    intro t ht; rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨k.isLt, hHdr.2.1⟩
    · exact h1.seenKyber_lt t ht
  exact SigVMInv.ofStruct hS h1.roKey_le
    (allKV_mono hInv.roVal_le (fun _ _ ⟨c, dk, hv, hc, hrk, hck, hpk⟩ => ⟨c, dk, hv, Nat.le_trans hc hCtrGe, hrk, hck, hpk⟩))
    hFgLBytes h1.prin_bytes h1.spk_bytes hOpkBytes h1.sess_bytes hRespB hSeenLt
    h1.advKeyPows_bytes h1.targetPk_le h1.forgery_bytes

/-! ## 3. Phase 1 (`pos1`, `pos2`, `pos3`, `pos4?`) -/

section Eval

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat} {S : Setup}

private def accFinPart1Stmt : FStmt := seqList [
  .getField 7 2 0, .getField 8 2 1, .getField 9 2 2, .getField 10 3 0, .getField 11 3 1, .getField 12 11 0,
  .getField 11 11 1, .getField 13 11 0, .getField 11 11 1, .getField 11 11 1, .getField 14 11 0, .getField 15 11 1,
  .getField 16 4 0, .getField 17 4 1, .getField 18 4 2, .getField 19 6 0, .getField 20 6 1, .constBytesLit 21 [],
  .getField 22 17 2, .getField 23 17 3, .call 24 idSigComputePos [21, 22, 10, 23],
  .getField 25 16 1, .getField 16 16 2, .call 25 idSigComputePos [21, 25, 12, 16],
  .call 22 idSigComputePos [21, 22, 12, 23],
  .ifTrue 1 (seqList [.call 19 idSigMkSecretPos [19], .mkTag 19 1 19]) (seqList [.constUnit 19, .mkTag 19 0 19]) ]

private def vsWithFg {S : Setup} (vs : SigVMState S) (fgL' : List FgPatchEntry)
    (fgSess' : List (Nat × FgPatchEntry)) (fgCtr' : Nat) : SigVMState S :=
  { st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with fgL := fgL' } } },
    roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' }

private def vsMidOf {S : Setup} (vs : SigVMState S) (isOpk : Bool) (k j thirdVal : Nat)
    (fgL' : List FgPatchEntry) (fgSess' : List (Nat × FgPatchEntry)) (fgCtr' : Nat) : SigVMState S :=
  let opk' := if isOpk then vs.st.inner.fg.base.opkEntries.map (fun p =>
      if p.1 == (k, j, thirdVal) then (p.1, { p.2 with consumed := true }) else p)
    else vs.st.inner.fg.base.opkEntries
  let uOpk' := if isOpk then (k, j, thirdVal) :: vs.st.inner.fg.base.usedRecvOPK else vs.st.inner.fg.base.usedRecvOPK
  let uNo' := if isOpk then vs.st.inner.fg.base.usedRecvNoOPK else (k, j, thirdVal) :: vs.st.inner.fg.base.usedRecvNoOPK
  let base' := { vs.st.inner.fg.base with opkEntries := opk', usedRecvOPK := uOpk', usedRecvNoOPK := uNo' }
  { st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with base := base', fgL := fgL' } } },
    roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' }

private def vsPreRespOf {S : Setup} (vs : SigVMState S) (isOpk : Bool) (k j thirdVal : Nat)
    (hdr : HandshakeHdr) (fgL' : List FgPatchEntry) (fgSess' : List (Nat × FgPatchEntry)) (fgCtr' : Nat) : SigVMState S :=
  let m := vsMidOf vs isOpk k j thirdVal fgL' fgSess' fgCtr'
  let seen' := (k, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: m.st.inner.fg.base.seenKyberBaseKeys
  { m with st := { m.st with inner := { m.st.inner with fg := { m.st.inner.fg with base := { m.st.inner.fg.base with seenKyberBaseKeys := seen' } } } } }

private def accFinOpkStmt : FStmt :=
  .ifTrue 1 (seqList [.getField 21 0 3, .call 21 idSigMapConsumeOpk [21, 7, 8, 9], .setField 0 0 3 21,
      .mkTuple 21 [7, 8, 9], .getField 11 0 6, .mkCons 11 21 11, .setField 0 0 6 11,
      .getField 18 18 4, .mkTag 18 1 18])
    (seqList [.mkTuple 21 [7, 8, 9], .getField 11 0 7, .mkCons 11 21 11, .setField 0 0 7 11,
      .constUnit 18, .mkTag 18 0 18])

private def accFinTailStmt : FStmt :=
  seqList [.setField 24 24 10 21, .getField 21 0 5, .mkCons 21 24 21, .setField 0 0 5 21,
    .ifTrue 5 (seqList [.constUnit 21, .mkTag 21 7 21, .mkTuple 0 [0, 21]])
      (seqList [.mkTag 21 8 20, .mkTuple 0 [0, 21]])]

private def accFinPostPartStmt : FStmt :=
  .seq (.getTag 11 21) (.seq (.constNat 6 1) (.seq (.natOp 11 .eq 11 6)
    (.seq (.ifTrue 11 (seqList [.getPay 21 21, .getField 21 21 10])
      (.call 21 (cryptoBaseId + idSampleDRKey96) [])) accFinTailStmt)))

private def accFinPostOpkStmt : FStmt :=
  .seq (.getField 21 0 8) (.seq (.mkTuple 11 [7, 14, 13, 12]) (.seq (.mkCons 21 11 21)
    (.seq (.setField 0 0 8 21) (.seq (.mkTuple 22 [8, 9]) (.seq (.mkTuple 22 [7, 22])
      (.seq (.ifTrue 1 (.mkTag 22 2 22) (.mkTag 22 3 22)) (.seq (.getField 17 17 5)
        (.seq (.constBool 25 false) (.seq (.mkTuple 24 [22, 16, 23, 18, 17, 10, 12, 15, 5, 20, 20, 25, 25])
          (.seq (.getField 21 0 4) (.seq (.call 21 idFindPartner [21, 24]) accFinPostPartStmt)))))))))))

private def accFinPart2Stmt : FStmt :=
  .seq (.getField 21 0 12) (.seq (.getField 11 0 13) (.seq (.getField 6 0 14)
    (.seq (.call 24 idSigFgPatchOnline [24, 25, 22, 19, 20, 21, 11, 6])
      (.seq (.getField 20 24 0) (.seq (.getField 21 24 1) (.seq (.getField 11 24 2)
        (.seq (.getField 6 24 3) (.seq (.setField 0 0 12 21) (.seq (.setField 0 0 13 11)
          (.seq (.setField 0 0 14 6) (.seq accFinOpkStmt accFinPostOpkStmt)))))))))))

private abbrev accFinMidMap (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) (ss : Bytes)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) : SigEvalBase.RegMap :=
  [(0, sigVMStateToFVal vs), (1, .bool isOpk), (5, .bool senderHonest), (7, .nat k.val),
   (8, .nat j.val), (9, .nat thirdVal), (10, .bytes hdr.ikAPk), (12, .bytes hdr.ekAPk),
   (13, .nat hdr.spkId.toNat), (14, .nat hdr.pqspkId.toNat), (15, .bytes hdr.kemCt),
   (16, .bytes kEntry.ikAPk), (17, spkEntryToFVal (k.val, j.val) bEntry),
   (18, opkOptToFVal k.val j.val thirdVal oEntry?), (19, optToFVal fgPoSToFVal pos4?),
   (20, .bytes ss), (22, fgPoSToFVal pos3), (23, .bytes bEntry.spkPk),
   (24, fgPoSToFVal pos1), (25, fgPoSToFVal pos2)]

private abbrev accFinOpkMap (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv)
    (thirdVal : Nat) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) (drKeyReal : DRKey)
    (fgL' : List FgPatchEntry) (fgSess' : List (Nat × FgPatchEntry)) (fgCtr' : Nat) : SigEvalBase.RegMap :=
  [(0, sigVMStateToFVal (vsMidOf vs isOpk k.val j.val thirdVal fgL' fgSess' fgCtr')),
   (1, .bool isOpk), (5, .bool senderHonest), (7, .nat k.val), (8, .nat j.val), (9, .nat thirdVal),
   (10, .bytes hdr.ikAPk), (12, .bytes hdr.ekAPk), (13, .nat hdr.spkId.toNat),
   (14, .nat hdr.pqspkId.toNat), (15, .bytes hdr.kemCt), (16, .bytes kEntry.ikAPk),
   (17, spkEntryToFVal (k.val, j.val) bEntry),
   (18, optToFVal .bytes (if isOpk then oEntry?.map (·.opkPk) else none)),
   (20, drKeyToFVal drKeyReal), (23, .bytes bEntry.spkPk)]

private theorem eval_accFin_part1
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (b : QueryBudget)
    {fuel' : Nat} (hFuel2 : 2 ≤ fuel')
    (vs : SigVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) (dh4Check ss : Bytes) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) accFinPart1Stmt
      (mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .tuple [.nat k.val, .nat j.val, .nat thirdVal],
        handshakeHdrToFVal hdr,
        .tuple [prinEntryToFVal k.val kEntry, spkEntryToFVal (k.val, j.val) bEntry,
          opkOptToFVal k.val j.val thirdVal oEntry?],
        .bool senderHonest, .tuple [.bytes dh4Check, .bytes ss]])
      (sigComputePosSpec emitPrim [] bEntry.spkSk hdr.ikAPk bEntry.spkPk >>= fun pos1 =>
       sigComputePosSpec emitPrim [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk >>= fun pos2 =>
       sigComputePosSpec emitPrim [] bEntry.spkSk hdr.ekAPk bEntry.spkPk >>= fun pos3 =>
       (fun pos4? => (pos1, pos2, pos3, pos4?)) <$> sigAcceptPos4Spec emitPrim isOpk dh4Check)
      (fun r e c =>
        let (pos1, pos2, pos3, pos4?) := r
        EnvAgrees e (accFinMidMap vs isOpk k j thirdVal kEntry bEntry oEntry? hdr senderHonest ss pos1 pos2 pos3 pos4?) ∧
        c.q ≤ 7 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → hdrBytesLe maxB hdr →
          kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
          bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB →
          (isOpk = true → dh4Check.length ≤ 2 ^ 14) →
          fgPoSBytesLe maxB pos1 ∧ fgPoSBytesLe maxB pos2 ∧ fgPoSBytesLe maxB pos3 ∧
          (∀ p4, pos4? = some p4 → fgPoSBytesLe maxB p4) ∧
          c.steps ≤ 7 * primUnitStep (cS + 2) maxB + 150 ∧
          c.bulk ≤ 7 * primUnitBulk cB maxB ∧
          c.heap ≤ 7 * primUnitHeap (cH + 3) maxB + 115)) := by
  have hFuel1 : 1 ≤ fuel' := Nat.le_trans (nat_le_ble rfl) hFuel2
  refine evalOk_peel (n := 20) (envAgrees_mkCalleeEnv _) rfl fun e0 hA0 => ?_
  refine evalOk_seq_k (eval_call_computePos_sig hO hC tO S b hFuel2 24 21 22 10 23 e0
    [] bEntry.spkSk hdr.ikAPk bEntry.spkPk (hA0.get 21 rfl) (hA0.get 22 rfl) (hA0.get 10 rfl) (hA0.get 23 rfl))
    fun pos1 e1 c1 ⟨he1, hc1q, hc1b⟩ => ?_
  have hA1 := he1 ▸ hA0.update 24 (fgPoSToFVal pos1)
  refine evalOk_peel (n := 2) hA1 rfl fun e2 hA2 => ?_
  refine evalOk_seq_k (eval_call_computePos_sig hO hC tO S b hFuel2 25 21 25 12 16 e2
    [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk (hA2.get 21 rfl) (hA2.get 25 rfl) (hA2.get 12 rfl) (hA2.get 16 rfl))
    fun pos2 e3 c3 ⟨he3, hc3q, hc3b⟩ => ?_
  have hA3 := he3 ▸ hA2.update 25 (fgPoSToFVal pos2)
  refine evalOk_seq_k (eval_call_computePos_sig hO hC tO S b hFuel2 22 21 22 12 23 e3
    [] bEntry.spkSk hdr.ekAPk bEntry.spkPk (hA3.get 21 rfl) (hA3.get 22 rfl) (hA3.get 12 rfl) (hA3.get 23 rfl))
    fun pos3 e4 c4 ⟨he4, hc4q, hc4b⟩ => ?_
  have hA4 := he4 ▸ hA3.update 22 (fgPoSToFVal pos3)
  have hPos4 : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
      (.ifTrue 1 (.seq (.call 19 idSigMkSecretPos [19]) (.mkTag 19 1 19)) (.seq (.constUnit 19) (.mkTag 19 0 19))) e4
      (sigAcceptPos4Spec emitPrim isOpk dh4Check)
      (fun pos4? e5 c5 =>
        EnvAgrees e5 (accFinMidMap vs isOpk k j thirdVal kEntry bEntry oEntry? hdr senderHonest ss pos1 pos2 pos3 pos4?) ∧
        c5.q ≤ 1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → (isOpk = true → dh4Check.length ≤ 2 ^ 14) →
          (∀ p4, pos4? = some p4 → fgPoSBytesLe maxB p4) ∧
          c5.steps ≤ primUnitStep (cS + 2) maxB + 6 ∧ c5.bulk ≤ primUnitBulk cB maxB ∧
          c5.heap ≤ primUnitHeap (cH + 3) maxB + 6)) := by
    cases isOpk with
    | false =>
      dsimp only [sigAcceptPos4Spec]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine EvalOk.ifTrue_false (hA4.get 1 rfl) (evalOk_block hA4 rfl rfl fun e5 hA5 => ?_)
      refine ⟨.cons (hA5.get 0 rfl) (.cons (hA5.get 1 rfl) (.cons (hA5.get 5 rfl) (.cons (hA5.get 7 rfl)
        (.cons (hA5.get 8 rfl) (.cons (hA5.get 9 rfl) (.cons (hA5.get 10 rfl) (.cons (hA5.get 12 rfl)
        (.cons (hA5.get 13 rfl) (.cons (hA5.get 14 rfl) (.cons (hA5.get 15 rfl) (.cons (hA5.get 16 rfl)
        (.cons (hA5.get 17 rfl) (.cons (hA5.get 18 rfl) (.cons (hA5.get 19 rfl) (.cons (hA5.get 20 rfl)
        (.cons (hA5.get 22 rfl) (.cons (hA5.get 23 rfl) (.cons (hA5.get 24 rfl) (.cons (hA5.get 25 rfl) .nil))))))))))))))))))),
        nat_le_ble rfl, fun _ _ => ⟨(fun _ h => nomatch h), ?_, Nat.zero_le _, ?_⟩⟩
      · exact linLe_sound [primUnitStep (cS + 2) _] 3 (lv 0 + 6) rfl
      · exact linLe_sound [primUnitHeap (cH + 3) _] 4 (lv 0 + 6) rfl
    | true =>
      dsimp only [sigAcceptPos4Spec]; simp only [↓reduceIte]
      refine EvalOk.ifTrue_true (hA4.get 1 rfl) ?_
      refine (evalOk_seq_k (eval_call_mkSecretPos_sig hO hC tO S b hFuel1 19 19 e4 dh4Check (hA4.get 19 rfl))
        fun pos4 e5 c5 ⟨he5, ⟨_, hPos4Eq⟩, hc5q, hc5b⟩ => ?_).conseq (by rw [map_eq_bind_pure_comp]) (fun _ _ _ h => h)
      have hA5 := he5 ▸ hA4.update 19 (fgPoSToFVal pos4)
      refine evalOk_block hA5 rfl rfl fun e6 hA6 => ?_
      refine ⟨.cons (hA6.get 0 rfl) (.cons (hA6.get 1 rfl) (.cons (hA6.get 5 rfl) (.cons (hA6.get 7 rfl)
        (.cons (hA6.get 8 rfl) (.cons (hA6.get 9 rfl) (.cons (hA6.get 10 rfl) (.cons (hA6.get 12 rfl)
        (.cons (hA6.get 13 rfl) (.cons (hA6.get 14 rfl) (.cons (hA6.get 15 rfl) (.cons (hA6.get 16 rfl)
        (.cons (hA6.get 17 rfl) (.cons (hA6.get 18 rfl) (.cons (hA6.get 19 rfl) (.cons (hA6.get 20 rfl)
        (.cons (hA6.get 22 rfl) (.cons (hA6.get 23 rfl) (.cons (hA6.get 24 rfl) (.cons (hA6.get 25 rfl) .nil))))))))))))))))))),
        by simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero]; exact hc5q, fun hMB hDh4 => ?_⟩
      rcases hc5b hMB (le_maxB_of_le_2pow14 (hDh4 trivial) hMB) with ⟨hs5, hb5, hh5⟩
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
      exact ⟨(fun p4 hp4 => by cases hp4; rw [hPos4Eq]; exact ⟨hDh4 trivial, le_maxB_of_le_2pow14 (hDh4 trivial) hMB⟩),
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right hs5 1) 1) (linLe_sound [primUnitStep (cS + 2) _] (1 + (lv 0 + 3 + 1)) (lv 0 + 6) rfl),
        hb5, Nat.le_trans (Nat.add_le_add_right hh5 3) (linLe_sound [primUnitHeap (cH + 3) _] (lv 0 + 3) (lv 0 + 6) rfl)⟩
  refine hPos4.map_comp (fun pos4? => (pos1, pos2, pos3, pos4?)) fun pos4? e5 c5 ⟨hA5, hc5q, hc5b⟩ => ⟨hA5, ?_, ?_⟩
  · simp only [fcost_add_q_eq, Nat.zero_add, Nat.add_zero]
    exact Nat.le_trans (Nat.add_le_add hc1q (Nat.add_le_add hc3q (Nat.add_le_add hc4q hc5q))) (nat_le_ble rfl)
  · intro maxB hES hMB hHdr hKIkSk hKIkPk hSpkSk hSpkPk hDh4
    rcases hc1b hES hMB (Nat.zero_le _) hSpkSk hHdr.1 hSpkPk with ⟨hp1, hs1, hb1, hh1⟩
    rcases hc3b hES hMB (Nat.zero_le _) hKIkSk hHdr.2.1 hKIkPk with ⟨hp2, hs3, hb3, hh3⟩
    rcases hc4b hES hMB (Nat.zero_le _) hSpkSk hHdr.2.1 hSpkPk with ⟨hp3, hs4, hb4, hh4⟩
    rcases hc5b hMB hDh4 with ⟨hp4, hs5, hb5, hh5⟩
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
    refine ⟨hp1, hp2, hp3, hp4, ?_, ?_, ?_⟩
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add hs3 (Nat.add_le_add hs4 hs5)) _)) _)
        (linLe_sound [primUnitStep (cS + 2) maxB]
          (20 + (ls 2 0 + 38 + (2 + (ls 2 0 + 38 + (ls 2 0 + 38 + (lv 0 + 6)))))) (ls 7 0 + 150) rfl)
    · exact Nat.le_trans (Nat.add_le_add hb1 (Nat.add_le_add hb3 (Nat.add_le_add hb4 hb5)))
        (linLe_sound [primUnitBulk cB maxB] (ls 2 0 + (ls 2 0 + (ls 2 0 + lv 0))) (ls 7 0) rfl)
    · exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hh1 (Nat.add_le_add hh3 (Nat.add_le_add hh4 hh5))) 2)
        (linLe_sound [primUnitHeap (cH + 3) maxB] (2 + (ls 2 0 + 32 + (ls 2 0 + 32 + (ls 2 0 + 32 + (lv 0 + 6))))) (ls 7 0 + 115) rfl)

/-! ## 4. Phase 2 (`fgPatchOnline`, OPK/Replay/Seen, `findPartner`, `sampleDRKey96`) -/

private theorem eval_accFin_opk (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (oEntry? : Option OpkEntry)
    (hOpkSome : isOpk = true → ∃ oe, oEntry? = some oe) (hFuelOpk : vs.st.inner.fg.base.opkEntries.length + 1 ≤ fuel')
    (fgL' : List FgPatchEntry) (fgSess' : List (Nat × FgPatchEntry)) (fgCtr' : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (hdr : HandshakeHdr) (senderHonest : Bool) (drKeyReal : DRKey) (e : FEnv)
    (hA : EnvAgrees e [(0, sigVMStateToFVal (vsWithFg vs fgL' fgSess' fgCtr')), (1, .bool isOpk),
      (5, .bool senderHonest), (7, .nat k.val), (8, .nat j.val), (9, .nat thirdVal),
      (10, .bytes hdr.ikAPk), (12, .bytes hdr.ekAPk), (13, .nat hdr.spkId.toNat),
      (14, .nat hdr.pqspkId.toNat), (15, .bytes hdr.kemCt), (16, .bytes kEntry.ikAPk),
      (17, spkEntryToFVal (k.val, j.val) bEntry), (18, opkOptToFVal k.val j.val thirdVal oEntry?),
      (20, drKeyToFVal drKeyReal), (23, .bytes bEntry.spkPk)]) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) accFinOpkStmt e (pure ())
      (fun _ e' c =>
        EnvAgrees e' (accFinOpkMap vs isOpk k j thirdVal kEntry bEntry oEntry? hdr senderHonest drKeyReal fgL' fgSess' fgCtr') ∧
        c.q = 0 ∧ c.bulk ≤ 6 * mOn + 40 ∧ c.steps ≤ 32 * mOn + 35 ∧ c.heap ≤ 32 * mOn + 70) := by
  dsimp only [accFinOpkStmt]
  cases isOpk with
  | false =>
    refine EvalOk.ifTrue_false (hA.get 1 rfl) (evalOk_block hA rfl rfl fun e' hA' => ?_)
    refine ⟨.cons (hA'.get 0 rfl) (.cons (hA'.get 1 rfl) (.cons (hA'.get 5 rfl) (.cons (hA'.get 7 rfl)
      (.cons (hA'.get 8 rfl) (.cons (hA'.get 9 rfl) (.cons (hA'.get 10 rfl) (.cons (hA'.get 12 rfl)
      (.cons (hA'.get 13 rfl) (.cons (hA'.get 14 rfl) (.cons (hA'.get 15 rfl) (.cons (hA'.get 16 rfl)
      (.cons (hA'.get 17 rfl) (.cons (hA'.get 18 rfl) (.cons (hA'.get 20 rfl) (.cons (hA'.get 23 rfl) .nil))))))))))))))),
      by simp only [fcost_add_q_eq], ?_, ?_, ?_⟩
    all_goals simp only [fcost_add_bulk_eq, fcost_add_steps_eq, fcost_add_heap_eq,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
    · exact Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 40 _)
    · exact Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 35 _)
    · exact Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left 70 _)
  | true =>
    rcases hOpkSome rfl with ⟨oe, rfl⟩
    refine EvalOk.ifTrue_true (hA.get 1 rfl) (evalOk_peel (n := 1) hA rfl fun e1 hA1 => ?_)
    rcases eval_sigMapConsumeOpkFn (oracleSem := oracleSem) (sigFProg_get_revList tO S b)
      vs.st.inner.fg.base.opkEntries k.val j.val thirdVal hFuelOpk with ⟨eM, cM, hM, heM0, hcMq, hcMb, hcMs, hcMh⟩
    set opkEntries' := vs.st.inner.fg.base.opkEntries.map fun p =>
      if p.1 == (k.val, j.val, thirdVal) then (p.1, { p.2 with consumed := true }) else p
    have hCall : evalFStmt oracleSem (sigFProg tO S b) (fuel' + 1) (.call 21 idSigMapConsumeOpk [21, 7, 8, 9]) e1 =
        pure (some (Function.update e1 21 (eM 0), { steps := 6 } + cM)) := by
      have hStep := ShcrPureHelpers.evalFStmt_call_pure (oracleSem := oracleSem) (dst := 21) (args := [21, 7, 8, 9])
        (env := e1) (sigFProg_get_mapConsumeOpk tO S b) rfl
        (by simpa only [List.map_cons, List.map_nil, hA1.get 21 rfl, hA1.get 7 rfl, hA1.get 8 rfl, hA1.get 9 rfl, vsWithFg] using hM)
      simpa only [List.length_cons, List.length_nil] using hStep
    refine evalOk_seq_pureStmt hCall ?_
    have hA2 := (hA1.update 21 (eM 0)).rebind 21 (.list (opkEntries'.map fun p => opkEntryToFVal p.1 p.2))
      (by rw [Function.update_self, heM0])
    refine evalOk_block hA2 rfl rfl fun e3 hA3 => ?_
    refine ⟨.cons (hA3.get 0 rfl) (.cons (hA3.get 1 rfl) (.cons (hA3.get 5 rfl) (.cons (hA3.get 7 rfl)
      (.cons (hA3.get 8 rfl) (.cons (hA3.get 9 rfl) (.cons (hA3.get 10 rfl) (.cons (hA3.get 12 rfl)
      (.cons (hA3.get 13 rfl) (.cons (hA3.get 14 rfl) (.cons (hA3.get 15 rfl) (.cons (hA3.get 16 rfl)
      (.cons (hA3.get 17 rfl) (.cons (hA3.get 18 rfl) (.cons (hA3.get 20 rfl) (.cons (hA3.get 23 rfl) .nil))))))))))))))),
      by simp only [fcost_add_q_eq, hcMq], ?_, ?_, ?_⟩
    · simp only [fcost_add_bulk_eq, List.length_set, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
      exact Nat.add_le_add_right (Nat.le_trans hcMb (Nat.mul_le_mul_left 6 hSt.opk_len_on)) 40
    · simp only [fcost_add_steps_eq, Nat.zero_add]
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.le_trans hcMs (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.opk_len_on) 16)) 6) _) 1) 1)
        (linLe_sound [mOn] (1 + (1 + (6 + (ls 32 0 + 16) + (1 + (4 + (1 + (1 + (1 + (1 + 1))))))))) (ls 32 0 + 35) rfl)
    · simp only [fcost_add_heap_eq, List.length_set, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hcMh (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hSt.opk_len_on) 8)) _)
        (linLe_sound [mOn] (ls 32 0 + 8 + (22 + (5 + (3 + (22 + 3))))) (ls 32 0 + 70) rfl)

private theorem eval_accFin_part2
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat} (hFuel' : mOff + mOn + 3 ≤ fuel')
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hSidInfo :
      (isOpk = true → ∃ (o : Fin S.N_opk) (oe : OpkEntry), thirdVal = o.val ∧
        sid = .recvOPK k j o ∧ oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) ∧
      (isOpk = false → ∃ (l : Fin S.N_no_opk), thirdVal = l.val ∧
        sid = .recvNoOPK k j l ∧ oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK))
    (hdr : HandshakeHdr) (senderHonest : Bool) (ss : Bytes)
    (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS) (e : FEnv)
    (hA : EnvAgrees e (accFinMidMap vs isOpk k j thirdVal kEntry bEntry oEntry? hdr senderHonest ss pos1 pos2 pos3 pos4?)) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) accFinPart2Stmt e
      (sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss vs.st.inner.fg.fgL vs.fgSess vs.fgCtr >>=
       fun p =>
         let rInit := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest p.1 p.1
         findPartnerSpec emitPrim PartnerFields.ofInit vs.st.inner.fg.base.sessions (PartnerFields.ofResp rInit) >>=
         fun partner? =>
         (match partner? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>=
         fun drKeyRand =>
         let rFin := { rInit with drKeyRand := drKeyRand }
         pure (mkSigAcceptState vs isOpk k j thirdVal hdr p.2.1 p.2.2.1 p.2.2.2 rFin,
           if senderHonest then KeyIndResponse.acceptFreshResp else .drKeyResp p.1))
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧
        c.q ≤ 8 * mOn + 4 * (mOff + mOn) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          kEntry.ikAPk.length ≤ maxB → bEntry.spkPk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
          (∀ oe, oEntry? = some oe → oe.opkPk.length ≤ maxB) →
          fgPoSBytesLe maxB pos1 → fgPoSBytesLe maxB pos2 → fgPoSBytesLe maxB pos3 →
          (∀ p4, pos4? = some p4 → fgPoSBytesLe maxB p4) → ss.length ≤ 2 ^ 14 →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ 8 * (mOn * primUnitStep (cS + 2) maxB) + 127 * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 450 ∧
          c.bulk ≤ 8 * (mOn * primUnitBulk cB maxB) + 8 * (mOn * maxB) + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 180 ∧
          c.heap ≤ 8 * (mOn * primUnitHeap (cH + 3) maxB) + 127 * mOn + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 535)) := by
  have hFgLen : vs.st.inner.fg.fgL.length ≤ mOff + mOn := by
    rw [hSt.shadow.listRel.fgL_length]; exact hSt.fgCtr_le
  have hFuelFg : vs.st.inner.fg.fgL.length + 3 ≤ fuel' := Nat.le_trans (Nat.add_le_add_right hFgLen 3) hFuel'
  have hFuelOn3 : mOn + 3 ≤ fuel' := Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left mOn mOff) 3) hFuel'
  have hFuelOpk : vs.st.inner.fg.base.opkEntries.length + 1 ≤ fuel' :=
    Nat.le_trans (Nat.add_le_add hSt.opk_len_on (nat_le_ble rfl)) hFuelOn3
  have hFuelPart : vs.st.inner.fg.base.sessions.length + 3 ≤ fuel' :=
    Nat.le_trans (Nat.add_le_add_right hSt.sess_len_on 3) hFuelOn3
  have hSidShort :
      (isOpk = true → ∃ (o : Fin S.N_opk) (oe : OpkEntry), thirdVal = o.val ∧
        sid = .recvOPK k j o ∧ (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) ∧
      (isOpk = false → ∃ (l : Fin S.N_no_opk), thirdVal = l.val ∧
        sid = .recvNoOPK k j l ∧ (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK) :=
    ⟨fun h => by rcases hSidInfo.1 h with ⟨o, oe, h1, h2, _, h4⟩; exact ⟨o, oe, h1, h2, h4⟩,
     fun h => by rcases hSidInfo.2 h with ⟨l, h1, h2, _, h4⟩; exact ⟨l, h1, h2, h4⟩⟩
  have hOpkSome : isOpk = true → ∃ oe, oEntry? = some oe := fun h => by
    rcases hSidInfo.1 h with ⟨_, oe, _, _, hEq, _⟩; exact ⟨oe, hEq⟩
  have hSidEq : sessionIdToFVal sid = .tagged (if isOpk then 2 else 3)
      (.tuple [.nat k.val, .tuple [.nat j.val, .nat thirdVal]]) := by
    cases isOpk with
    | true => rcases hSidShort.1 rfl with ⟨o, _, rfl, rfl, _⟩; rfl
    | false => rcases hSidShort.2 rfl with ⟨l, rfl, rfl, _⟩; rfl
  refine evalOk_peel (n := 3) hA rfl fun e0 hA0 => ?_
  refine evalOk_seq_k (evalOk_with_support (eval_call_fgPatchOnline_sig hO hDdh tO S b
    24 24 25 22 19 20 21 11 6 e0 pos1 pos2 pos3 pos4? ss vs.st.inner.fg.fgL vs.fgSess vs.fgCtr
    (hA0.get 24 rfl) (hA0.get 25 rfl) (hA0.get 22 rfl) (hA0.get 19 rfl) (hA0.get 20 rfl)
    (hA0.get 21 rfl) (hA0.get 11 rfl) (hA0.get 6 rfl) hFuelFg))
    fun ⟨drKeyReal, fgL', fgSess', fgCtr'⟩ e1 c1 ⟨hFgSupp, he1, _, hFgSessLen, hFgCtrLe, hSh', hFgBytes, hc1q, hc1s, hc1b, hc1h⟩ => ?_
  have hCtrGe := fgPatchOnline_ctr_ge hFgSupp
  have hA1 := he1 ▸ hA0.update 24 (.tuple [drKeyToFVal drKeyReal, .list (fgL'.map fgPatchEntryToFVal),
    .list (fgSess'.map fgSessEntryToFVal), .nat fgCtr'])
  refine evalOk_peel (n := 7) hA1 rfl fun e2 hA2 => ?_
  have hA2opk : EnvAgrees e2 [(0, sigVMStateToFVal (vsWithFg vs fgL' fgSess' fgCtr')), (1, .bool isOpk),
      (5, .bool senderHonest), (7, .nat k.val), (8, .nat j.val), (9, .nat thirdVal),
      (10, .bytes hdr.ikAPk), (12, .bytes hdr.ekAPk), (13, .nat hdr.spkId.toNat),
      (14, .nat hdr.pqspkId.toNat), (15, .bytes hdr.kemCt), (16, .bytes kEntry.ikAPk),
      (17, spkEntryToFVal (k.val, j.val) bEntry), (18, opkOptToFVal k.val j.val thirdVal oEntry?),
      (20, drKeyToFVal drKeyReal), (23, .bytes bEntry.spkPk)] :=
    .cons (by rw [hA2.get 0 rfl]; rfl) (.cons (hA2.get 1 rfl) (.cons (hA2.get 5 rfl) (.cons (hA2.get 7 rfl)
    (.cons (hA2.get 8 rfl) (.cons (hA2.get 9 rfl) (.cons (hA2.get 10 rfl) (.cons (hA2.get 12 rfl)
    (.cons (hA2.get 13 rfl) (.cons (hA2.get 14 rfl) (.cons (hA2.get 15 rfl) (.cons (hA2.get 16 rfl)
    (.cons (hA2.get 17 rfl) (.cons (hA2.get 18 rfl) (.cons (hA2.get 20 rfl) (.cons (hA2.get 23 rfl) .nil)))))))))))))))
  refine evalOk_seq_unit (eval_accFin_opk tO b vs hSt isOpk k j thirdVal oEntry? hOpkSome hFuelOpk
    fgL' fgSess' fgCtr' kEntry bEntry hdr senderHonest drKeyReal e2 hA2opk)
    fun _ e3 c3 ⟨hA3, hc3q, hc3b, hc3s, hc3h⟩ => ?_
  set rInit := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest drKeyReal drKeyReal
  set vsPreResp := vsPreRespOf vs isOpk k.val j.val thirdVal hdr fgL' fgSess' fgCtr'
  refine evalOk_peel (n := 6) hA3 rfl fun e3a hA3a => ?_
  have hTagSid : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (.ifTrue 1 (.mkTag 22 2 22) (.mkTag 22 3 22)) e3a (pure ())
      (fun _ e3b c3b =>
        EnvAgrees e3b [(0, sigVMStateToFVal vsPreResp), (5, .bool senderHonest),
          (10, .bytes hdr.ikAPk), (12, .bytes hdr.ekAPk), (15, .bytes hdr.kemCt),
          (16, .bytes kEntry.ikAPk), (17, spkEntryToFVal (k.val, j.val) bEntry),
          (18, optToFVal .bytes (if isOpk then oEntry?.map (·.opkPk) else none)),
          (20, drKeyToFVal drKeyReal), (22, sessionIdToFVal sid), (23, .bytes bEntry.spkPk)] ∧
        c3b = { steps := 2, heap := 3 }) := by
    cases isOpk with
    | true =>
      refine EvalOk.ifTrue_true (hA3a.get 1 rfl) (evalOk_block hA3a rfl rfl fun e3b hA3b => ?_)
      exact ⟨.cons (by rw [hA3b.get 0 rfl]; rfl) (.cons (hA3b.get 5 rfl) (.cons (hA3b.get 10 rfl) (.cons (hA3b.get 12 rfl)
        (.cons (hA3b.get 15 rfl) (.cons (hA3b.get 16 rfl) (.cons (hA3b.get 17 rfl) (.cons (hA3b.get 18 rfl)
        (.cons (hA3b.get 20 rfl) (.cons (by rw [hA3b.get 22 rfl, hSidEq]; rfl) (.cons (hA3b.get 23 rfl) .nil)))))))))), rfl⟩
    | false =>
      refine EvalOk.ifTrue_false (hA3a.get 1 rfl) (evalOk_block hA3a rfl rfl fun e3b hA3b => ?_)
      exact ⟨.cons (by rw [hA3b.get 0 rfl]; rfl) (.cons (hA3b.get 5 rfl) (.cons (hA3b.get 10 rfl) (.cons (hA3b.get 12 rfl)
        (.cons (hA3b.get 15 rfl) (.cons (hA3b.get 16 rfl) (.cons (hA3b.get 17 rfl) (.cons (hA3b.get 18 rfl)
        (.cons (hA3b.get 20 rfl) (.cons (by rw [hA3b.get 22 rfl, hSidEq]; rfl) (.cons (hA3b.get 23 rfl) .nil)))))))))), rfl⟩
  refine evalOk_seq_unit hTagSid fun _ e3b c3b ⟨hA3b, hc3bEq⟩ => ?_
  refine evalOk_peel (n := 4) hA3b rfl fun e4 hA4 => ?_
  refine evalOk_seq_k (eval_call_findPartner_sig hO hC tO S b initSessToFVal PartnerFields.ofInit
    hasPartnerFields_init vs.st.inner.fg.base.sessions (hasPartnerFields_resp rInit)
    21 21 24 e4 (by rw [hA4.get 21 rfl]; rfl) (by rw [hA4.get 24 rfl]; rfl) hFuelPart)
    fun partner? e5 c5 ⟨he5, hPartMem, hc5q, hc5b⟩ => ?_
  have hA5 := he5 ▸ hA4.update 21 (optToFVal initSessToFVal partner?)
  have hTail : ∀ (drKeyRand : DRKey) (e7 : FEnv),
      EnvAgrees e7 [(0, sigVMStateToFVal vsPreResp), (5, .bool senderHonest),
        (20, drKeyToFVal drKeyReal), (21, drKeyToFVal drKeyRand), (24, respSessToFVal rInit)] →
      EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) accFinTailStmt e7
        (pure (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' { rInit with drKeyRand := drKeyRand },
          if senderHonest then KeyIndResponse.acceptFreshResp else .drKeyResp drKeyReal))
        (fun r e8 c8 =>
          r = (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' { rInit with drKeyRand := drKeyRand },
            if senderHonest then KeyIndResponse.acceptFreshResp else .drKeyResp drKeyReal) ∧
          e8 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
          c8.q = 0 ∧ c8.bulk = 33 ∧ c8.steps ≤ 12 ∧ c8.heap ≤ 48) := by
    intro drKeyRand e7 hA7
    refine evalOk_peel (n := 4) hA7 rfl fun e7a hA7a => ?_
    cases senderHonest with
    | true =>
      refine EvalOk.ifTrue_true (hA7a.get 5 rfl) (evalOk_block hA7a rfl rfl fun e8 hA8 => ?_)
      refine ⟨rfl, by rw [hA8.get 0 rfl]; rfl, rfl, ?_, ?_, ?_⟩
      all_goals simp only [fcost_add_bulk_eq, fcost_add_steps_eq, fcost_add_heap_eq,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
      all_goals exact nat_le_ble rfl
    | false =>
      refine EvalOk.ifTrue_false (hA7a.get 5 rfl) (evalOk_block hA7a rfl rfl fun e8 hA8 => ?_)
      refine ⟨rfl, by rw [hA8.get 0 rfl]; rfl, rfl, ?_, ?_, ?_⟩
      all_goals simp only [fcost_add_bulk_eq, fcost_add_steps_eq, fcost_add_heap_eq,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
      all_goals exact nat_le_ble rfl
  have hPostPart : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) accFinPostPartStmt e5
      ((match partner? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
        let rFin := { rInit with drKeyRand := drKeyRand }
        pure (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' rFin,
          if senderHonest then KeyIndResponse.acceptFreshResp else .drKeyResp drKeyReal))
      (fun r e8 cP => e8 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          kEntry.ikAPk.length ≤ maxB → bEntry.spkPk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
          (∀ oe, oEntry? = some oe → oe.opkPk.length ≤ maxB) →
          (∀ e ∈ fgL', fgPatchEntryBytesLe maxB e) →
          drKeyReal.rootKey.length ≤ maxB → drKeyReal.chainKey.length ≤ maxB → drKeyReal.pqrKey.length ≤ maxB →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2) ∧
        cP.q = 0 ∧ cP.bulk = 33 ∧ cP.steps ≤ 123 ∧ cP.heap ≤ 164) := by
    have hPostSplit : ∀ {dk : DRKey} {e7 : FEnv} {c7 : FCost},
        EnvAgrees e7 [(0, sigVMStateToFVal vsPreResp), (5, .bool senderHonest),
          (20, drKeyToFVal drKeyReal), (21, drKeyToFVal dk), (24, respSessToFVal rInit)] →
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs →
          dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB) →
        c7.q = 0 → c7.bulk = 0 → c7.steps ≤ 108 → c7.heap ≤ 110 →
        EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) accFinTailStmt e7
          (pure (mkSigAcceptState vs isOpk k j thirdVal hdr fgL' fgSess' fgCtr' { rInit with drKeyRand := dk },
            if senderHonest then KeyIndResponse.acceptFreshResp else .drKeyResp drKeyReal))
          (fun r e8 c8 => e8 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
            r.1.st.inner.targetParty = vs.st.inner.targetParty ∧ r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
            SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧
            (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
              kEntry.ikAPk.length ≤ maxB → bEntry.spkPk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
              (∀ oe, oEntry? = some oe → oe.opkPk.length ≤ maxB) →
              (∀ e ∈ fgL', fgPatchEntryBytesLe maxB e) →
              drKeyReal.rootKey.length ≤ maxB → drKeyReal.chainKey.length ≤ maxB → drKeyReal.pqrKey.length ≤ maxB →
              SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2) ∧
            (c7 + c8).q = 0 ∧ (c7 + c8).bulk = 33 ∧ (c7 + c8).steps ≤ 120 ∧ (c7 + c8).heap ≤ 158) := by
      intro dk e7 c7 hA7 hDkB h7q h7b h7s h7h
      have ⟨hStruct', hRU'⟩ := mkSigAcceptState_struct hSt hRU hSidShort (hdr := hdr)
        (rFin := { rInit with drKeyRand := dk }) rfl (hSh' _ _ hSt.shadow) hCtrGe hFgCtrLe hFgSessLen
      refine (hTail dk e7 hA7).conseq rfl fun r e8 c8 ⟨hrEq, he8_0, hc8q, hc8b, hc8s, hc8h⟩ => by
        subst hrEq
        refine ⟨he8_0, rfl, rfl, hStruct', hRU', ?_,
          by simp only [fcost_add_q_eq, h7q, hc8q],
          by simp only [fcost_add_bulk_eq, h7b, hc8b, Nat.zero_add],
          by simp only [fcost_add_steps_eq]; exact Nat.le_trans (Nat.add_le_add h7s hc8s) (nat_le_ble rfl),
          by simp only [fcost_add_heap_eq]; exact Nat.le_trans (Nat.add_le_add h7h hc8h) (nat_le_ble rfl)⟩
        intro maxB hMB hInv hHdr hKIkPk hSpkPk hPqPk hOpkPk hFgL' hDkR1 hDkR2 hDkR3
        rcases hDkB hMB hInv with ⟨hDkN1, hDkN2, hDkN3⟩
        have hOpkPkB : ∀ pk, ({ rInit with drKeyRand := dk }).opkPk? = some pk → pk.length ≤ maxB := by
          intro pk hpk; cases isOpk with
          | false => simp [rInit, mkAcceptRespEntry] at hpk
          | true => simp only [rInit, mkAcceptRespEntry, ↓reduceIte, Option.map_eq_some_iff] at hpk
                    rcases hpk with ⟨oe, hoe, rfl⟩; exact hOpkPk oe hoe
        refine ⟨mkSigAcceptState_inv hInv hRU hSidShort hHdr (rFin := { rInit with drKeyRand := dk }) rfl
          (hSh' _ _ hSt.shadow) hCtrGe hFgCtrLe hFgSessLen hFgL'
          ⟨hKIkPk, hSpkPk, hOpkPkB, hPqPk, hHdr.1, hHdr.2.1, hHdr.2.2, hDkR1, hDkR2, hDkR3, hDkN1, hDkN2, hDkN3⟩, ?_⟩
        cases senderHonest with | true => trivial | false => exact ⟨hDkR1, hDkR2, hDkR3⟩
    cases partner? with
    | some p =>
      refine evalOk_peel (n := 3) hA5 rfl fun e6 hA6 => ?_
      have hStep : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
          (.ifTrue 11 (seqList [.getPay 21 21, .getField 21 21 10]) (.call 21 (cryptoBaseId + idSampleDRKey96) [])) e6 (pure p.drKeyRand)
          (fun dk e7 c7 => dk = p.drKeyRand ∧ EnvAgrees e7 [(0, sigVMStateToFVal vsPreResp), (5, .bool senderHonest),
            (20, drKeyToFVal drKeyReal), (21, drKeyToFVal dk), (24, respSessToFVal rInit)] ∧
            c7.q = 0 ∧ c7.bulk = 0 ∧ c7.steps ≤ 108 ∧ c7.heap ≤ 110) :=
        EvalOk.ifTrue_true (hA6.get 11 rfl) (evalOk_block hA6 rfl rfl fun e7 hA7 =>
          ⟨rfl, .cons (hA7.get 0 rfl) (.cons (hA7.get 5 rfl) (.cons (hA7.get 20 rfl) (.cons (hA7.get 21 rfl)
            (.cons (by rw [hA7.get 24 rfl]; rfl) .nil)))), rfl, rfl, nat_le_ble rfl, nat_le_ble rfl⟩)
      refine evalOk_seq_k hStep fun dk e7 c7 ⟨hDkEq, hA7, h7q, h7b, h7s, h7h⟩ => ?_
      refine (hPostSplit hA7 (fun _ hInv => ?_) h7q h7b h7s h7h).conseq rfl ?_
      · subst hDkEq; have hp := hInv.sess_bytes p (hPartMem p rfl)
        exact ⟨hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · intro r e8 c8 ⟨h0, h1, h2, h3, h4, h5, hq, hb, hs, hh⟩
        refine ⟨h0, h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
        · simp only [fcost_add_q_eq, Nat.zero_add]; exact hq
        · simp only [fcost_add_bulk_eq, Nat.zero_add]; exact hb
        · simp only [fcost_add_steps_eq] at hs ⊢; exact Nat.le_trans (Nat.add_le_add_left hs _) (nat_le_ble rfl)
        · simp only [fcost_add_heap_eq] at hh ⊢; exact Nat.le_trans (Nat.add_le_add_left hh _) (nat_le_ble rfl)
    | none =>
      refine evalOk_peel (n := 3) hA5 rfl fun e6 hA6 => ?_
      have hStep : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
          (.ifTrue 11 (seqList [.getPay 21 21, .getField 21 21 10]) (.call 21 (cryptoBaseId + idSampleDRKey96) [])) e6 sampleDRKey96VM
          (fun dk e7 c7 => EnvAgrees e7 [(0, sigVMStateToFVal vsPreResp), (5, .bool senderHonest),
            (20, drKeyToFVal drKeyReal), (21, drKeyToFVal dk), (24, respSessToFVal rInit)] ∧
            dk.rootKey.length = 32 ∧ dk.chainKey.length = 32 ∧ dk.pqrKey.length = 32 ∧
            c7.q = 0 ∧ c7.bulk = 0 ∧ c7.steps ≤ 108 ∧ c7.heap ≤ 110) := by
        refine EvalOk.ifTrue_false (hA6.get 11 rfl) ((eval_call_sampleDRKey96_sig tO S b 21 e6).conseq rfl fun dk e7 c7 ⟨he7, hr, hc, hp, hc7Eq⟩ => ?_)
        have hA7 := he7 ▸ hA6.update 21 (drKeyToFVal dk)
        exact ⟨.cons (hA7.get 0 rfl) (.cons (hA7.get 5 rfl) (.cons (hA7.get 20 rfl) (.cons (hA7.get 21 rfl)
            (.cons (by rw [hA7.get 24 rfl]; rfl) .nil)))), hr, hc, hp,
          by simp only [fcost_add_q_eq, hc7Eq, sampleDRKey96Cost],
          by simp only [fcost_add_bulk_eq, hc7Eq, sampleDRKey96Cost],
          by simp only [fcost_add_steps_eq, hc7Eq, sampleDRKey96Cost]; exact nat_le_ble rfl,
          by simp only [fcost_add_heap_eq, hc7Eq, sampleDRKey96Cost]; exact nat_le_ble rfl⟩
      refine evalOk_seq_k hStep fun dk e7 c7 ⟨hA7, hr, hc, hp, h7q, h7b, h7s, h7h⟩ => ?_
      refine (hPostSplit hA7
        (fun hMB _ => ⟨hr ▸ le_maxB_of_le_32 (Nat.le_refl 32) hMB, hc ▸ le_maxB_of_le_32 (Nat.le_refl 32) hMB,
          hp ▸ le_maxB_of_le_32 (Nat.le_refl 32) hMB⟩) h7q h7b h7s h7h).conseq rfl ?_
      intro r e8 c8 ⟨h0, h1, h2, h3, h4, h5, hq, hb, hs, hh⟩
      refine ⟨h0, h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_⟩
      · simp only [fcost_add_q_eq, Nat.zero_add]; exact hq
      · simp only [fcost_add_bulk_eq, Nat.zero_add]; exact hb
      · simp only [fcost_add_steps_eq] at hs ⊢; exact Nat.le_trans (Nat.add_le_add_left hs _) (nat_le_ble rfl)
      · simp only [fcost_add_heap_eq] at hh ⊢; exact Nat.le_trans (Nat.add_le_add_left hh _) (nat_le_ble rfl)
  refine hPostPart.conseq rfl fun r e8 cP ⟨he8_0, hTp, hSb, hSt', hRU', hInvResp, hcPq, hcPb, hcPs, hcPh⟩ =>
    ⟨he8_0, hTp, hSb, hSt', hRU', ?_, ?_⟩
  · simp only [fcost_add_q_eq, hc3q, hc3bEq, hcPq, Nat.zero_add, Nat.add_zero]
    rw [Nat.add_comm]
    exact Nat.add_le_add (Nat.le_trans hc5q (Nat.mul_le_mul_left 8 hSt.sess_len_on))
      (Nat.le_trans hc1q (Nat.mul_le_mul_left 4 hFgLen))
  · intro maxB hES hMB hInv hHdr hKIkPk hSpkPk hPqPk hOpkPk hp1 hp2 hp3 hp4 hSs
    rcases hFgBytes (le_maxB_of_le_32 (Nat.le_refl 32) hMB) hp1 hp2 hp3 hp4 hSs
      (le_maxB_of_le_2pow14 hSs hMB) hInv.fgL_bytes with ⟨hFgL', hDkR1, hDkR2, hDkR3⟩
    rcases hInvResp hMB hInv hHdr hKIkPk hSpkPk hPqPk hOpkPk hFgL' hDkR1 hDkR2 hDkR3 with ⟨hInv', hRespB⟩
    have hOpkPkB : ∀ pk, rInit.opkPk? = some pk → pk.length ≤ maxB := by
      intro pk hpk; cases isOpk with
      | false => simp [rInit, mkAcceptRespEntry] at hpk
      | true => simp only [rInit, mkAcceptRespEntry, ↓reduceIte, Option.map_eq_some_iff] at hpk
                rcases hpk with ⟨oe, hoe, rfl⟩; exact hOpkPk oe hoe
    rcases hc5b hES hMB ⟨hKIkPk, hSpkPk, hOpkPkB, hPqPk, hHdr.1, hHdr.2.1, hHdr.2.2⟩
      (fun s hs => by have hb := hInv.sess_bytes s hs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩) with ⟨hs5, hb5, hh5⟩
    have hs1' := Nat.le_trans hc1s (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLen) 170)
    have hh1' := Nat.le_trans hc1h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLen) 160)
    have hb1' : c1.bulk ≤ (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) :=
      Nat.le_trans hc1b (Nat.mul_le_mul hFgLen (Nat.add_le_add_left (fgMatchBulkCap_le_of_bytesLe hp1 hp2 hp3 hp4 hSs) _))
    have hs5' := Nat.le_trans hs5 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.sess_len_on) 16)
    have hb5' := Nat.le_trans hb5 (Nat.mul_le_mul_right _ hSt.sess_len_on)
    have hh5' := Nat.le_trans hh5 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.sess_len_on) 12)
    have hb3' : c3.bulk ≤ mOn * maxB + 40 :=
      Nat.le_trans hc3b (Nat.add_le_add_right (Nat.mul_comm mOn 6 ▸ Nat.mul_le_mul_left mOn (Nat.le_trans (nat_le_ble rfl : 6 ≤ 2 ^ 17) hMB)) 40)
    simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq, hc3bEq, hcPb,
      List.length_set, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
    refine ⟨hInv', hRespB, ?_, ?_, ?_⟩
    · rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 8, Nat.mul_comm mOn 8, Nat.mul_assoc 8 mOn, Nat.mul_comm mOn 95] at hs5'
      exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hs1' (Nat.add_le_add_left (Nat.add_le_add hc3s
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hs5' hcPs) _) _) _)) _)) _)
        (linLe_sound [mOn * primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
          (3 + (lv 2 + 170 + (7 + (ls 32 1 + 35 + (14 + (2 + (17 + (ls 8 0 + ls 95 1 + 16 + 123))))))))
          (ls 8 0 + ls 127 1 + lv 2 + 450) rfl)
    · rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 8, Nat.mul_comm mOn 8, Nat.mul_assoc 8 mOn,
        ← Nat.mul_assoc mOn 7, Nat.mul_comm mOn 7, Nat.mul_assoc 7 mOn] at hb5'
      rw [Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hb1' ⊢
      exact Nat.le_trans (Nat.add_le_add hb1' (Nat.add_le_add_left (Nat.add_le_add hb3'
          (Nat.add_le_add_left (Nat.add_le_add_right hb5' 33) 20)) 60))
        (linLe_sound [mOn * primUnitBulk cB maxB, mOn * maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
          (lv 2 + (60 + (lv 1 + 40 + (20 + (ls 8 0 + ls 7 1 + 33)))))
          (ls 8 0 + ls 8 1 + lv 2 + 180) rfl)
    · rw [Nat.mul_add mOn, ← Nat.mul_assoc mOn 8, Nat.mul_comm mOn 8, Nat.mul_assoc 8 mOn, Nat.mul_comm mOn 95] at hh5'
      exact Nat.le_trans (Nat.add_le_add hh1' (Nat.add_le_add_left (Nat.add_le_add hc3h
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hh5' hcPh) _) _) _)) _))
        (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
          (lv 2 + 160 + (66 + (ls 32 1 + 70 + (39 + (3 + (17 + (ls 8 0 + ls 95 1 + 12 + 164)))))))
          (ls 8 0 + ls 127 1 + lv 2 + 535) rfl)

/-! ## 5. Main Theorem (`eval_sigAcceptFinishFn`) -/

theorem eval_sigAcceptFinishFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat} (hFuel : mOff + mOn + 4 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs) (hRU : SigRespUsedInv vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) (dh4Check ss : Bytes)
    (hSidInfo : (isOpk = true → ∃ (o : Fin S.N_opk) (oe : OpkEntry), thirdVal = o.val ∧ sid = .recvOPK k j o ∧ oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.st.inner.fg.base.usedRecvOPK) ∧
      (isOpk = false → ∃ (l : Fin S.N_no_opk), thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧ oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.st.inner.fg.base.usedRecvNoOPK)) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigAcceptFinishFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, .bool isOpk, .tuple [.nat k.val, .nat j.val, .nat thirdVal],
        handshakeHdrToFVal hdr, .tuple [prinEntryToFVal k.val kEntry, spkEntryToFVal (k.val, j.val) bEntry,
          opkOptToFVal k.val j.val thirdVal oEntry?], .bool senderHonest, .tuple [.bytes dh4Check, .bytes ss]])
      (sigAcceptFinishSpec emitPrim emitDdh vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr senderHonest dh4Check ss)
      (fun r e' c => e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧ r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧ SigRespUsedInv r.1 ∧ c.q ≤ 8 * mOn + 4 * (mOff + mOn) + 7 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs → hdrBytesLe maxB hdr →
          kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
          bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
          (∀ oe, oEntry? = some oe → oe.opkPk.length ≤ maxB) → (isOpk = true → dh4Check.length ≤ 2 ^ 14) → ss.length ≤ 2 ^ 14 →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ (8 * mOn + 7) * primUnitStep (cS + 2) maxB + 127 * mOn + (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 600 ∧
          c.bulk ≤ (8 * mOn + 7) * primUnitBulk cB maxB + 8 * mOn * maxB + (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 180 ∧
          c.heap ≤ (8 * mOn + 7) * primUnitHeap (cH + 3) maxB + 127 * mOn + (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 650)) := by
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, (Nat.sub_add_cancel (Nat.le_trans (nat_le_ble rfl) hFuel)).symm⟩
  have hFuel' : mOff + mOn + 3 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  have hFuel2 : 2 ≤ fuel' := Nat.le_trans (nat_le_ble rfl) hFuel'
  have hBody : sigAcceptFinishFn.body = .seq accFinPart1Stmt accFinPart2Stmt := rfl
  rw [hBody]; dsimp only [sigAcceptFinishSpec]
  have hBindEq := bind_seq_4
    (sigComputePosSpec emitPrim [] bEntry.spkSk hdr.ikAPk bEntry.spkPk)
    (fun _ => sigComputePosSpec emitPrim [] kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk)
    (fun _ _ => sigComputePosSpec emitPrim [] bEntry.spkSk hdr.ekAPk bEntry.spkPk)
    (fun _ _ _ => sigAcceptPos4Spec emitPrim isOpk dh4Check)
    (fun pos1 pos2 pos3 pos4? => sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss vs.st.inner.fg.fgL vs.fgSess vs.fgCtr >>= fun p =>
      let rInit := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest p.1 p.1
      findPartnerSpec emitPrim PartnerFields.ofInit vs.st.inner.fg.base.sessions (PartnerFields.ofResp rInit) >>= fun partner? =>
      (match partner? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
      let rFin := { rInit with drKeyRand := drKeyRand }
      pure (mkSigAcceptState vs isOpk k j thirdVal hdr p.2.1 p.2.2.1 p.2.2.2 rFin,
        if senderHonest then KeyIndResponse.acceptFreshResp else .drKeyResp p.1))
  refine (evalOk_seq_k (eval_accFin_part1 hO hC tO b hFuel2 vs isOpk k j thirdVal kEntry bEntry oEntry? hdr senderHonest dh4Check ss)
    fun ⟨pos1, pos2, pos3, pos4?⟩ e1 c1 ⟨hA1, hc1q, hc1b⟩ => ?_).conseq hBindEq (fun _ _ _ h => h)
  refine (eval_accFin_part2 hO hC hDdh tO b hFuel' vs hSt hRU isOpk k j thirdVal sid
    kEntry bEntry oEntry? hSidInfo hdr senderHonest ss pos1 pos2 pos3 pos4? e1 hA1).conseq rfl
    fun r e2 c2 ⟨he2_0, hTp, hSb, hSt', hRU', hc2q, hc2b⟩ =>
    ⟨he2_0, hTp, hSb, hSt', hRU', by simp only [fcost_add_q_eq]; rw [Nat.add_comm]; exact Nat.add_le_add hc2q hc1q, ?_⟩
  intro maxB hES hMB hInv hHdr hKIkSk hKIkPk hSpkSk hSpkPk hPqPk hOpkPk hDh4 hSs
  rcases hc1b hES hMB hHdr hKIkSk hKIkPk hSpkSk hSpkPk hDh4 with ⟨hp1, hp2, hp3, hp4, hs1, hb1, hh1⟩
  rcases hc2b hES hMB hInv hHdr hKIkPk hSpkPk hPqPk hOpkPk hp1 hp2 hp3 hp4 hSs with ⟨hInv', hRespB, hs2, hb2, hh2⟩
  simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq]
  refine ⟨hInv', hRespB, ?_, ?_, ?_⟩
  · rw [Nat.add_mul (8 * mOn) 7, Nat.mul_assoc 8 mOn]
    exact Nat.le_trans (Nat.add_le_add hs1 hs2)
      (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
        (ls 7 1 + 150 + (ls 8 0 + ls 127 2 + lv 3 + 450)) (ls 8 0 + ls 7 1 + ls 127 2 + lv 3 + 600) rfl)
  · rw [Nat.add_mul (8 * mOn) 7, Nat.mul_assoc 8 mOn, Nat.mul_assoc 8 mOn]
    rw [Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hb2 ⊢
    exact Nat.le_trans (Nat.add_le_add hb1 hb2)
      (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
        (ls 7 1 + (ls 8 0 + ls 8 2 + lv 3 + 180)) (ls 8 0 + ls 7 1 + ls 8 2 + lv 3 + 180) rfl)
  · rw [Nat.add_mul (8 * mOn) 7, Nat.mul_assoc 8 mOn]
    exact Nat.le_trans (Nat.add_le_add hh1 hh2)
      (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
        (ls 7 1 + 115 + (ls 8 0 + ls 127 2 + lv 3 + 535)) (ls 8 0 + ls 7 1 + ls 127 2 + lv 3 + 650) rfl)

end Eval

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigAcceptFinishEval
