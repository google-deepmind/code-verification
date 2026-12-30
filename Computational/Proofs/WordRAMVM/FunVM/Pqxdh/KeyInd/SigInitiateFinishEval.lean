/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval -- proof-setup: allow-public-import

/-!
# FunVM KeyInd `Sig` Initiate-Finish Evaluation (`sigInitiateFinishFn`)

Symbolic evaluation (`EvalOk`) and invariant preservation (`SigVMStructInv` / `SigVMInv`
with `mOn → mOn + 1`) for `sigInitiateFinishFn` (`idSigInitiateFinish`).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval

public section

open _root_.SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndResponse PreKeyBundleInput PrimQuery PrincipalEntry QueryBudget SessionId Setup
  SigQuery DdhQuery SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security (FgPatchEntry FgPoS)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FProg FStmt FVal FVar
  OracleHandler evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal idPrimX25519 idPrimX25519Base
  idSampleDRKey96 optToFVal sampleDRKey96VM seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (cryptoBaseId handshakeHdrToFVal
  idFindPartner keyIndRespToFVal preKeyBundleToFVal sessionIdToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  bundleBytesLe hdrBytesLe initSessToFVal prinEntryToFVal respSessToFVal
  shortAns_x25519Base_len shortAns_x25519_len spkEntryToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort primUnitBulk
  primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (PartnerFields
  findPartnerSpec hasPartnerFields_init hasPartnerFields_resp)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (idSigComputePos
  idSigFgPatchOnline idSigLookupSpkSk idSigMkSecretPos sigFProg sigInitiateFinishFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase (EnvAgrees SigVMInv
  SigVMState SigVMStructInv advKeyPowToFVal envAgrees_mkCalleeEnv evalOk_block evalOk_of_runBlock
  evalOk_peel evalOk_peel_regs fgPatchEntryBytesLe fgPatchEntryToFVal fgPoSBytesLe fgPoSToFVal
  fgSessEntryToFVal le_maxB_of_le_2pow14 le_maxB_of_le_32 linLe_sound ls lv nat_le_ble
  sigFProg_get_lookupSpkSk sigVMStateToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigListEval (eval_sigLookupSpkSkFn
  fcost_add_bulk_eq fcost_add_heap_eq fcost_add_q_eq fcost_add_steps_eq sigLookupSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigDdhMatchEval (ddhUnitBulk ddhUnitHeap
  ddhUnitStep evalOk_seq_k eval_call_sampleDRKey96_sig eval_call_x25519_sig
  fgMatchBulkCap_le_of_bytesLe sigComputePosSpec sigMkSecretPosSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigPatchEval (sigFgPatchOnlineSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigCallWrapEval (eval_call_computePos_sig
  eval_call_fgPatchOnline_sig eval_call_findPartner_sig eval_call_mkSecretPos_sig
  eval_call_x25519Base_sig primUnitHeap_mono primUnitStep_mono)

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

theorem evalOk_with_support {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post) :
    EvalOk oracleSem p fuel s env comp (fun a e c => a ∈ support comp ∧ post a e c) := by
  rcases h with ⟨m, hm1, hm2, hm3⟩
  refine ⟨m, hm1, fun t ht => ⟨?_, hm2 t ht⟩, hm3⟩
  rw [← hm1, MonadAttach.support_map]; exact ⟨t, ht, rfl⟩

theorem allKV_mono {t : AvlTree} {P Q : Bytes → FVal → Prop}
    (h : t.AllKV P) (hImp : ∀ k v, P k v → Q k v) : t.AllKV Q := by
  induction t with
  | empty => trivial
  | node k v l r _ ihl ihr => exact ⟨hImp k v h.1, ihl h.2.1, ihr h.2.2⟩

theorem fgPatchOnline_ctr_ge {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes}
    {fgL : List FgPatchEntry} {fgSess : List (Nat × FgPatchEntry)} {fgCtr : Nat}
    {r : DRKey × List FgPatchEntry × List (Nat × FgPatchEntry) × Nat}
    (hMem : r ∈ support (sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss fgL fgSess fgCtr)) :
    fgCtr ≤ r.2.2.2 := by
  dsimp only [sigFgPatchOnlineSpec] at hMem
  simp only [mem_support_bind_iff] at hMem
  rcases hMem with ⟨hit, _, hRest⟩
  cases hit with
  | some dk => simp only [mem_support_pure_iff] at hRest; subst hRest; exact Nat.le_refl _
  | none =>
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hRest
    rcases hRest with ⟨dk, _, rfl⟩; exact Nat.le_succ _

private theorem x25519_steps_le_primUnit {cS maxB : Nat} :
    21 + 64 * cS * maxB ≤ primUnitStep (cS + 2) maxB := by
  dsimp only [primUnitStep]; rw [Nat.add_comm 21]
  exact Nat.add_le_add (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right cS 2))) (nat_le_ble rfl)

private theorem x25519_heap_le_primUnit {cH maxB : Nat} :
    28 + 64 * cH * maxB ≤ primUnitHeap (cH + 3) maxB := by
  dsimp only [primUnitHeap]; rw [Nat.add_comm 28]
  exact Nat.add_le_add (Nat.mul_le_mul_right maxB (Nat.mul_le_mul_left 64 (Nat.le_add_right cH 3))) (nat_le_ble rfl)

private theorem eval_call_lookupSpkSk_sig
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat}
    (dst vSpks vAdv vPk : FVar) (env : FEnv)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) (adv : List (Bytes × Bytes)) (spkPk : Bytes)
    (hSpks : env vSpks = .list (spks.map fun e => spkEntryToFVal e.1 e.2))
    (hAdv : env vAdv = .list (adv.map advKeyPowToFVal)) (hPk : env vPk = .bytes spkPk)
    (hFuel : max spks.length adv.length + 2 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.call dst idSigLookupSpkSk [vSpks, vAdv, vPk]) env
      (sigLookupSpkSkSpec emitPrim spks adv spkPk)
      (fun sk e' c => e' = Function.update env dst (.bytes sk) ∧
        (sk = [] ∨ (∃ e ∈ spks, e.2.spkSk = sk) ∨ (∃ p ∈ adv, p.1 = sk)) ∧
        c.q ≤ spks.length + 1 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → spkPk.length ≤ maxB →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) → (∀ p ∈ adv, p.2.length ≤ maxB) →
          let L := spks.length + adv.length + 1
          c.steps ≤ L * (primUnitStep (cS + 2) maxB + 28) + 29 ∧
          c.bulk ≤ L * (primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ L * (primUnitHeap (cH + 3) maxB + 28) + 24) := by
  refine EvalOk.call (sigFProg_get_lookupSpkSk tO S b) rfl ?_
  simp only [List.map, hSpks, hAdv, hPk]
  refine (eval_sigLookupSpkSkFn hO hC tO S b spks adv spkPk hFuel).conseq rfl
    fun sk e0 c ⟨he0, hSrc, hq, hCost⟩ =>
      ⟨by rw [he0], hSrc, by simpa [fcost_add_q_eq] using hq,
        fun {maxB} hShort hMax hPkB hSpksB hAdvB =>
          let ⟨hS, hB0, hH⟩ := hCost hShort hMax hPkB hSpksB hAdvB
          ⟨by simp only [fcost_add_steps_eq, List.length_cons, List.length_nil]
              exact Nat.le_trans (Nat.add_le_add_left hS 5)
                (linLe_sound [_] (5 + (lv 0 + 24)) (lv 0 + 29) rfl),
           by simpa [fcost_add_bulk_eq] using hB0,
           by simpa [fcost_add_heap_eq] using hH⟩⟩

private theorem eval_dhSecretPos
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel)
    (dst vSk vPk : FVar) (env : FEnv) (sk pk : Bytes)
    (hSk : env vSk = .bytes sk) (hPk : env vPk = .bytes pk) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1)
      (.seq (.call dst (cryptoBaseId + idPrimX25519) [vSk, vPk]) (.call dst idSigMkSecretPos [dst]))
      env (emitPrim (.x25519 sk pk) >>= sigMkSecretPosSpec emitPrim)
      (fun pos e' c => e' = Function.update env dst (fgPoSToFVal pos) ∧ c.q ≤ 2 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          sk.length ≤ maxB → pk.length ≤ maxB →
          fgPoSBytesLe maxB pos ∧
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 3 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB) := by
  refine evalOk_seq_k (eval_call_x25519_sig hO hC tO S b dst vSk vPk env sk pk hSk hPk)
    fun dh e1 c1 ⟨he1, hDhMem, hc1q, hc1Cost⟩ => ?_
  refine (eval_call_mkSecretPos_sig hO hC tO S b hFuel dst dst e1 dh
      (by rw [he1]; simp [Function.update])).conseq rfl
    fun pos e2 c2 ⟨he2, hEx, hc2q, hc2Cost⟩ => ?_
  refine ⟨by rw [he2, he1]; funext v; by_cases hv : v = dst <;> simp [Function.update, hv],
    by simpa only [fcost_add_q_eq] using Nat.add_le_add hc1q hc2q,
    fun {maxB} hShort hMax hSkB hPkB => by
      have hDh14 := shortAns_x25519_len (hShort _ _ hDhMem)
      have hDhB := le_maxB_of_le_2pow14 hDh14 hMax
      obtain ⟨hc1s, hc1b, hc1h⟩ := hc1Cost hMax hSkB hPkB
      obtain ⟨hc2s, hc2b, hc2h⟩ := hc2Cost hMax hDhB
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq]
      exact ⟨by rcases hEx with ⟨_, rfl⟩; exact ⟨hDh14, hDhB⟩,
        Nat.le_trans (Nat.add_le_add (Nat.le_trans hc1s x25519_steps_le_primUnit) hc2s)
          (linLe_sound [primUnitStep (cS + 2) maxB] (lv 0 + (lv 0 + 3)) (ls 2 0 + 3) rfl),
        Nat.le_trans (Nat.add_le_add (Nat.le_trans hc1b (Nat.le_add_right _ 64)) hc2b)
          (linLe_sound [primUnitBulk cB maxB] (lv 0 + lv 0) (ls 2 0) rfl),
        Nat.le_trans (Nat.add_le_add (Nat.le_trans hc1h x25519_heap_le_primUnit) hc2h)
          (linLe_sound [primUnitHeap (cH + 3) maxB] (lv 0 + lv 0) (ls 2 0) rfl)⟩⟩

/-! ## 1. Spec & Invariant Preservation -/

@[expose] def sigInitFinishPos4Spec
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (ekASk : Bytes) : Option (UInt32 × Bytes) → OracleComp (unifSpec + W) (Option FgPoS)
  | none => pure none
  | some (_, opkPk) => do
      let dh4 ← emitPrim (.x25519 ekASk opkPk)
      let pos4 ← sigMkSecretPosSpec emitPrim dh4
      pure (some pos4)

@[expose] def initHonestPeer : Option (Nat × PrincipalEntry) → Option Nat
  | some (uB, pe) => if pe.corrupted then none else some uB
  | none => none

@[expose] def initFresh : Option (Nat × PrincipalEntry) → Bool
  | some (_, pe) => !pe.corrupted
  | none => false

@[expose] def initResp (drKeyReal : DRKey) (hdr : HandshakeHdr) :
    Option (Nat × PrincipalEntry) → KeyIndResponse
  | some _ => .hdrResp hdr
  | none => .initUnfreshResp drKeyReal hdr

@[expose] def sigInitiateFinishSpec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (vs : SigVMState S) (sid : SessionId S) (uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (peer? : Option (Nat × PrincipalEntry))
    (ekASk ss kemCt : Bytes) :
    OracleComp (unifSpec + W) (SigVMState S × KeyIndResponse) := do
  let ekAPk ← emitPrim (.x25519Base ekASk)
  let spkSk ← sigLookupSpkSkSpec emitPrim vs.st.inner.fg.base.spkBundles
    vs.st.inner.fg.advKeyPows bundle.spkB
  let pos1 ← sigComputePosSpec emitPrim uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
  let dh2 ← emitPrim (.x25519 ekASk bundle.ikB)
  let pos2 ← sigMkSecretPosSpec emitPrim dh2
  let dh3 ← emitPrim (.x25519 ekASk bundle.spkB)
  let pos3 ← sigMkSecretPosSpec emitPrim dh3
  let pos4? ← sigInitFinishPos4Spec emitPrim ekASk bundle.opkB?
  let (drKeyReal, fgL', fgSess', fgCtr') ← sigFgPatchOnlineSpec emitDdh pos1 pos2 pos3 pos4? ss
    vs.st.inner.fg.fgL vs.fgSess vs.fgCtr
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := initHonestPeer peer?, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := false, opkHonest := false,
    pqspkHonest := false, ekASk := ekASk, fresh := initFresh peer?,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  let partner? ← findPartnerSpec emitPrim PartnerFields.ofResp vs.st.inner.fg.base.respSessions
    (PartnerFields.ofInit sessEntry)
  let drKeyRand ← match partner? with
    | some p => pure p.drKeyRand
    | none => sampleDRKey96VM (W := W)
  let sess' := { sessEntry with drKeyRand := drKeyRand } :: vs.st.inner.fg.base.sessions
  let base' := { vs.st.inner.fg.base with sessions := sess' }
  let fg' := { vs.st.inner.fg with base := base', fgL := fgL' }
  let vs' : SigVMState S := {
    st := { vs.st with inner := { vs.st.inner with fg := fg' } }
    roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' }
  return (vs', initResp drKeyReal hdr peer?)

private theorem sigInitFinish_struct {S : Setup} {mOn mOff : Nat}
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (fgL' : List FgPatchEntry) (fgSess' : List (Nat × FgPatchEntry)) (fgCtr' : Nat)
    (hSh' : SigEvalBase.SigShadowInv fgL' vs.st.inner.fg.rawRoCache vs.roTree fgSess' fgCtr')
    (hFgSessLen : fgSess'.length ≤ vs.fgSess.length + 1)
    (hFgCtrLe : fgCtr' ≤ vs.fgCtr + 1)
    (hRoValLe : vs.roTree.AllKV (fun _ v => ∃ ctr dk, v = SigEvalBase.roTreeValToFVal (ctr, dk) ∧ ctr ≤ fgCtr'))
    (sessNew : KeyIndInitiatorEntry S)
    (hNotMem : sessNew.sid ∉ vs.st.inner.fg.base.sessions.map (·.sid)) :
    let base' := { vs.st.inner.fg.base with sessions := sessNew :: vs.st.inner.fg.base.sessions }
    let fg' := { vs.st.inner.fg with base := base', fgL := fgL' }
    let vs' : SigVMState S := {
      st := { vs.st with inner := { vs.st.inner with fg := fg' } }
      roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' }
    SigVMStructInv S (mOn + 1) mOff vs' :=
  { hSt.mono (Nat.le_succ mOn) (Nat.le_refl mOff) with
    shadow := hSh', roVal_form := hRoValLe
    fgCtr_le := Nat.le_trans hFgCtrLe (Nat.succ_le_succ hSt.fgCtr_le)
    fgSess_len := Nat.le_trans hFgSessLen (Nat.succ_le_succ hSt.fgSess_len)
    sess_nodup := List.nodup_cons.mpr ⟨hNotMem, hSt.sess_nodup⟩
    sess_len_on := Nat.succ_le_succ hSt.sess_len_on }

private theorem partnerFields_resp_bytesLe {S : Setup} {mOn mOff maxB : Nat}
    {vs : SigVMState S} (hInv : SigVMInv S mOn mOff maxB vs)
    {r : KeyIndRespEntry S} (hr : r ∈ vs.st.inner.fg.base.respSessions) :
    (PartnerFields.ofResp r).bytesLe maxB :=
  let hb := hInv.resp_bytes r hr
  ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩

/-! ## 2. Part 1 Helper: Compute `ekAPk`, `pos1`, `pos2`, `pos3`, `pos4?` -/

private theorem evalFStmt_seq_assoc {p : FProg} {fuel : Nat} (s1 s2 s3 : FStmt) (env : FEnv) :
    evalFStmt oracleSem p fuel (.seq s1 (.seq s2 s3)) env =
      evalFStmt oracleSem p fuel (.seq (.seq s1 s2) s3) env := by
  simp only [FunVM.Syntax.evalFStmt_seq, FunVM.Syntax.fOptBind, FunVM.Syntax.fOptMap, bind_assoc]
  congr 1; funext r1; cases r1 with
  | none => simp
  | some rc1 =>
    simp only [bind_assoc]; congr 1; funext r2; cases r2 with
    | none => simp
    | some rc2 =>
      simp only [bind_assoc, pure_bind]; congr 1; funext r3; cases r3 with
      | none => simp
      | some rc3 => simp [FCost.add_assoc]

private theorem evalOk_seq_reassoc {p : FProg} {fuel : Nat} {s1 s2 s3 : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel (.seq (.seq s1 s2) s3) env comp post) :
    EvalOk oracleSem p fuel (.seq s1 (.seq s2 s3)) env comp post := by
  rcases h with ⟨m, hm1, hm2, hm3⟩; exact ⟨m, hm1, hm2, by rw [evalFStmt_seq_assoc, hm3]⟩

private def initPos4Stmt : FStmt :=
  .ifTrue 19 (seqList [
    .getPay 17 10, .getField 24 17 1,
    .call 24 (cryptoBaseId + idPrimX25519) [13, 24],
    .call 24 idSigMkSecretPos [24], .mkTag 24 1 24 ])
    (seqList [.constUnit 24, .mkTag 24 0 24])

private theorem eval_initPos4
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (S : Setup) (b : QueryBudget) {fuel : Nat} (hFuel : 1 ≤ fuel)
    (env : FEnv) (ekASk : Bytes) (opkB? : Option (UInt32 × Bytes))
    (h10 : env 10 = optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) opkB?)
    (h13 : env 13 = .bytes ekASk) (h19 : env 19 = .bool opkB?.isSome) :
    EvalOk oracleSem (sigFProg tO S b) (fuel + 1) initPos4Stmt env
      (sigInitFinishPos4Spec emitPrim ekASk opkB?)
      (fun pos4? e' c => (∀ v, v ≠ 17 → v ≠ 24 → e' v = env v) ∧
        e' 24 = optToFVal fgPoSToFVal pos4? ∧ c.q ≤ 2 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ekASk.length ≤ maxB →
          (∀ p, opkB? = some p → p.2.length ≤ maxB) →
          (∀ p4, pos4? = some p4 → fgPoSBytesLe maxB p4) ∧
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB + 7 ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 4) := by
  dsimp only [initPos4Stmt]
  cases hOpk : opkB? with
  | none =>
    refine EvalOk.ifTrue_false (by simpa only [hOpk, Option.isSome_none] using h19)
      (evalOk_of_runBlock (m := []) .nil rfl rfl fun e1 hA1 hP1 => by
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
        exact ⟨fun v _ hv24 => hP1 v (by simp [SigEvalBase.rmGet, SigEvalBase.rmSet, Ne.symm hv24]),
          hA1.get 24 rfl, Nat.zero_le 2, fun _ _ _ _ => ⟨(fun _ h => nomatch h),
            Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _), Nat.zero_le _,
            Nat.le_trans (nat_le_ble rfl) (Nat.le_add_left _ _)⟩⟩)
  | some p =>
    rcases p with ⟨opkId, opkPk⟩
    have hA0 : EnvAgrees env [(10, .tagged 1 (.tuple [.nat opkId.toNat, .bytes opkPk])), (13, .bytes ekASk)] :=
      .cons (by rw [h10, hOpk]; rfl) (.cons h13 .nil)
    refine EvalOk.ifTrue_true (by simpa only [hOpk, Option.isSome_some] using h19)
      (evalOk_peel_regs (n := 2) hA0 rfl fun e1 hA1 hP1 => ?_)
    have he1Keep : ∀ v, v ≠ 17 → v ≠ 24 → e1 v = env v := fun v hv17 hv24 => by
      by_cases h10v : v = 10
      · subst h10v; exact (hA1.get 10 rfl).trans (Eq.symm (by rw [h10, hOpk]; rfl))
      · by_cases h13v : v = 13
        · subst h13v; exact (hA1.get 13 rfl).trans h13.symm
        · exact hP1 v (by simp [SigEvalBase.rmGet, SigEvalBase.rmSet, Ne.symm h10v, Ne.symm h13v, Ne.symm hv17, Ne.symm hv24])
    rw [show sigInitFinishPos4Spec emitPrim ekASk (some (opkId, opkPk)) =
        ((emitPrim (.x25519 ekASk opkPk) >>= sigMkSecretPosSpec emitPrim) >>= fun pos4 => pure (some pos4)) by
      simp [sigInitFinishPos4Spec]]
    refine evalOk_seq_reassoc (evalOk_seq_k (eval_dhSecretPos hO hC tO S b hFuel 24 13 24 e1 ekASk opkPk
        (hA1.get 13 rfl) (hA1.get 24 rfl)) fun pos4 e2 c2 ⟨he2, hc2q, hc2Cost⟩ => ?_)
    refine evalOk_of_runBlock (m := [(24, fgPoSToFVal pos4)]) (.cons (by simp [he2]) .nil) rfl rfl fun e3 hA3 hP3 => by
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.zero_add, Nat.add_zero]
      refine ⟨fun v hv17 hv24 => (hP3 v (by simp [SigEvalBase.rmGet, SigEvalBase.rmSet, hv24.symm])).trans
          (by rw [he2]; simp [Function.update, hv24, he1Keep v hv17 hv24]),
        hA3.get 24 rfl, hc2q, fun {maxB} hShort hMax hEkB hOpkB => ?_⟩
      obtain ⟨hPB, h2s, h2b, h2h⟩ := hc2Cost hShort hMax hEkB (hOpkB (opkId, opkPk) rfl)
      exact ⟨fun p4 hp4 => by cases hp4; exact hPB,
        Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right h2s 1) 2) 1)
          (linLe_sound [primUnitStep (cS + 2) maxB] (1 + (2 + (ls 2 0 + 3 + 1))) (ls 2 0 + 7) rfl),
        h2b,
        Nat.le_trans (Nat.add_le_add_right h2h 3)
          (linLe_sound [primUnitHeap (cH + 3) maxB] (ls 2 0 + 3) (ls 2 0 + 4) rfl)⟩

private def initPart1Stmt : FStmt := seqList [
  .getField 6 3 0, .getField 7 3 1, .getField 8 7 0, .getField 7 7 1,
  .getField 9 7 0, .getField 7 7 1, .getField 7 7 1,
  .getField 10 7 0, .getField 7 7 1, .getField 11 7 0, .getField 7 7 1,
  .getField 12 7 0,
  .getField 13 5 0, .getField 14 5 1, .getField 15 5 2,
  .call 16 (cryptoBaseId + idPrimX25519Base) [13],
  .getField 17 0 2, .getField 18 0 11, .call 19 idSigLookupSpkSk [17, 18, 9],
  .getField 20 2 1, .getField 21 2 2,
  .call 20 idSigComputePos [20, 19, 21, 9],
  .call 22 (cryptoBaseId + idPrimX25519) [13, 6], .call 22 idSigMkSecretPos [22],
  .call 23 (cryptoBaseId + idPrimX25519) [13, 9], .call 23 idSigMkSecretPos [23],
  .getTag 17 10, .constNat 18 1, .natOp 19 .eq 17 18, initPos4Stmt ]

private def initPart1Spec {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : SigVMState S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput) (ekASk : Bytes) :
    OracleComp (unifSpec + W) (Bytes × FgPoS × FgPoS × FgPoS × Option FgPoS) := do
  let ekAPk ← emitPrim (.x25519Base ekASk)
  let spkSk ← sigLookupSpkSkSpec emitPrim vs.st.inner.fg.base.spkBundles
    vs.st.inner.fg.advKeyPows bundle.spkB
  let pos1 ← sigComputePosSpec emitPrim uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
  let pos2 ← emitPrim (.x25519 ekASk bundle.ikB) >>= sigMkSecretPosSpec emitPrim
  let pos3 ← emitPrim (.x25519 ekASk bundle.spkB) >>= sigMkSecretPosSpec emitPrim
  let pos4? ← sigInitFinishPos4Spec emitPrim ekASk bundle.opkB?
  return (ekAPk, pos1, pos2, pos3, pos4?)

private theorem eval_initPart1 {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel' : Nat} (hFuel : mOn + 2 ≤ fuel')
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (sid : SessionId S) (u : Nat) (uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (peer? : Option (Nat × PrincipalEntry))
    (ekASk ss kemCt : Bytes) :
    EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) initPart1Stmt
      (mkCalleeEnv [sigVMStateToFVal vs, sessionIdToFVal sid, prinEntryToFVal u uEntry,
        preKeyBundleToFVal bundle, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?,
        .tuple [.bytes ekASk, .bytes ss, .bytes kemCt]])
      (initPart1Spec emitPrim vs uEntry bundle ekASk)
      (fun r e c =>
        EnvAgrees e [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid),
          (4, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?), (6, .bytes bundle.ikB),
          (8, .nat bundle.spkId.toNat), (9, .bytes bundle.spkB),
          (10, optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB?),
          (11, .nat bundle.pqspkId.toNat), (12, .bytes bundle.pqspkB), (14, .bytes ss),
          (15, .bytes kemCt), (16, .bytes r.1), (18, .nat 1), (19, .bool bundle.opkB?.isSome),
          (20, fgPoSToFVal r.2.1), (21, .bytes uEntry.ikAPk), (22, fgPoSToFVal r.2.2.1),
          (23, fgPoSToFVal r.2.2.2.1), (24, optToFVal fgPoSToFVal r.2.2.2.2)] ∧
        c.q ≤ mOn + 10 ∧
        ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
          uEntry.secIKA0.length ≤ maxB → uEntry.ikAPk.length ≤ maxB → ekASk.length ≤ 32 →
          r.1.length ≤ maxB ∧ fgPoSBytesLe maxB r.2.1 ∧ fgPoSBytesLe maxB r.2.2.1 ∧
          fgPoSBytesLe maxB r.2.2.2.1 ∧ (∀ p4, r.2.2.2.2 = some p4 → fgPoSBytesLe maxB p4) ∧
          c.steps ≤ (2 * mOn + 10) * primUnitStep (cS + 2) maxB + 56 * mOn + 170 ∧
          c.bulk ≤ (2 * mOn + 10) * primUnitBulk cB maxB + (2 * mOn + 1) * maxB ∧
          c.heap ≤ (2 * mOn + 10) * primUnitHeap (cH + 3) maxB + 56 * mOn + 120) := by
  have hFuel2 : 2 ≤ fuel' := Nat.le_trans (Nat.le_add_left 2 mOn) hFuel
  have hFuel1 : 1 ≤ fuel' := Nat.le_trans (nat_le_ble rfl) hFuel2
  have hFuelLk : max vs.st.inner.fg.base.spkBundles.length vs.st.inner.fg.advKeyPows.length + 2 ≤ fuel' :=
    Nat.le_trans (Nat.add_le_add_right (max_le hSt.spk_len_on hSt.advKeyPows_len) 2) hFuel
  dsimp only [initPart1Stmt, initPart1Spec, seqList]
  refine evalOk_peel (n := 15) (envAgrees_mkCalleeEnv [sigVMStateToFVal vs, sessionIdToFVal sid,
      prinEntryToFVal u uEntry, preKeyBundleToFVal bundle, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?,
      .tuple [.bytes ekASk, .bytes ss, .bytes kemCt]]) rfl fun e1 hA1raw => ?_
  have hA1 : EnvAgrees e1 [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid), (2, prinEntryToFVal u uEntry),
      (4, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?), (6, .bytes bundle.ikB),
      (8, .nat bundle.spkId.toNat), (9, .bytes bundle.spkB),
      (10, optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB?),
      (11, .nat bundle.pqspkId.toNat), (12, .bytes bundle.pqspkB), (13, .bytes ekASk),
      (14, .bytes ss), (15, .bytes kemCt)] :=
    .cons (hA1raw.get 0 rfl) (.cons (hA1raw.get 1 rfl) (.cons (hA1raw.get 2 rfl) (.cons (hA1raw.get 4 rfl)
    (.cons (hA1raw.get 6 rfl) (.cons (hA1raw.get 8 rfl) (.cons (hA1raw.get 9 rfl) (.cons (hA1raw.get 10 rfl)
    (.cons (hA1raw.get 11 rfl) (.cons (hA1raw.get 12 rfl) (.cons (hA1raw.get 13 rfl) (.cons (hA1raw.get 14 rfl)
    (.cons (hA1raw.get 15 rfl) .nil))))))))))))
  refine evalOk_seq_k (eval_call_x25519Base_sig hO hC tO S b 16 13 e1 ekASk (hA1.get 13 rfl))
    fun ekAPk e2 c2 ⟨he2Eq, hEkMem, hc2q, hc2Cost⟩ => ?_
  subst he2Eq
  refine evalOk_peel (n := 2) (hA1.update 16 (.bytes ekAPk)) rfl fun e3 hA3 => ?_
  refine evalOk_seq_k (eval_call_lookupSpkSk_sig hO hC tO S b 19 17 18 9 e3
      vs.st.inner.fg.base.spkBundles vs.st.inner.fg.advKeyPows bundle.spkB
      (hA3.get 17 rfl) (hA3.get 18 rfl) (hA3.get 9 rfl) hFuelLk)
    fun spkSk e4 c4 ⟨he4Eq, hSkSrc, hc4q, hc4Cost⟩ => ?_
  subst he4Eq
  refine evalOk_peel (n := 2) (hA3.update 19 (.bytes spkSk)) rfl fun e5 hA5 => ?_
  refine evalOk_seq_k (eval_call_computePos_sig hO hC tO S b hFuel2 20 20 19 21 9 e5
      uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
      (hA5.get 20 rfl) (hA5.get 19 rfl) (hA5.get 21 rfl) (hA5.get 9 rfl))
    fun pos1 e6 c6 ⟨he6Eq, hc6q, hc6Cost⟩ => ?_
  subst he6Eq
  have hA6 := hA5.update 20 (fgPoSToFVal pos1)
  refine evalOk_seq_reassoc (evalOk_seq_k (eval_dhSecretPos hO hC tO S b hFuel1 22 13 6 _ ekASk bundle.ikB
      (hA6.get 13 rfl) (hA6.get 6 rfl)) fun pos2 e7 c7 ⟨he7Eq, hc7q, hc7Cost⟩ => ?_)
  subst he7Eq
  have hA7 := hA6.update 22 (fgPoSToFVal pos2)
  refine evalOk_seq_reassoc (evalOk_seq_k (eval_dhSecretPos hO hC tO S b hFuel1 23 13 9 _ ekASk bundle.spkB
      (hA7.get 13 rfl) (hA7.get 9 rfl)) fun pos3 e8 c8 ⟨he8Eq, hc8q, hc8Cost⟩ => ?_)
  subst he8Eq
  have hA8 := hA7.update 23 (fgPoSToFVal pos3)
  have hFinish : ∀ {e9} {c1 c3 c5 c9 : FCost},
      EnvAgrees e9 [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid),
        (4, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?), (6, .bytes bundle.ikB),
        (8, .nat bundle.spkId.toNat), (9, .bytes bundle.spkB),
        (10, optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB?),
        (11, .nat bundle.pqspkId.toNat), (12, .bytes bundle.pqspkB), (13, .bytes ekASk),
        (14, .bytes ss), (15, .bytes kemCt), (16, .bytes ekAPk), (18, .nat 1),
        (19, .bool bundle.opkB?.isSome), (20, fgPoSToFVal pos1), (21, .bytes uEntry.ikAPk),
        (22, fgPoSToFVal pos2), (23, fgPoSToFVal pos3)] →
      c1.q = 0 → c1.bulk = 0 → c1.steps ≤ 15 → c1.heap = 0 →
      c3.q = 0 → c3.bulk = 0 → c3.steps ≤ 2 → c3.heap = 0 →
      c5.q = 0 → c5.bulk = 0 → c5.steps ≤ 2 → c5.heap = 0 →
      c9.q = 0 → c9.bulk = 0 → c9.steps ≤ 3 → c9.heap ≤ 6 →
      EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) initPos4Stmt e9
        (sigInitFinishPos4Spec emitPrim ekASk bundle.opkB? >>= fun pos4? => pure (ekAPk, pos1, pos2, pos3, pos4?))
        (fun r e10 c10 =>
          let c := (c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + (c8 + (c9 + c10)))))))))
          EnvAgrees e10 [(0, sigVMStateToFVal vs), (1, sessionIdToFVal sid),
            (4, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?), (6, .bytes bundle.ikB),
            (8, .nat bundle.spkId.toNat), (9, .bytes bundle.spkB),
            (10, optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB?),
            (11, .nat bundle.pqspkId.toNat), (12, .bytes bundle.pqspkB), (14, .bytes ss),
            (15, .bytes kemCt), (16, .bytes r.1), (18, .nat 1), (19, .bool bundle.opkB?.isSome),
            (20, fgPoSToFVal r.2.1), (21, .bytes uEntry.ikAPk), (22, fgPoSToFVal r.2.2.1),
            (23, fgPoSToFVal r.2.2.2.1), (24, optToFVal fgPoSToFVal r.2.2.2.2)] ∧
          c.q ≤ mOn + 10 ∧
          ∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
            uEntry.secIKA0.length ≤ maxB → uEntry.ikAPk.length ≤ maxB → ekASk.length ≤ 32 →
            r.1.length ≤ maxB ∧ fgPoSBytesLe maxB r.2.1 ∧ fgPoSBytesLe maxB r.2.2.1 ∧
            fgPoSBytesLe maxB r.2.2.2.1 ∧ (∀ p4, r.2.2.2.2 = some p4 → fgPoSBytesLe maxB p4) ∧
            c.steps ≤ (2 * mOn + 10) * primUnitStep (cS + 2) maxB + 56 * mOn + 170 ∧
            c.bulk ≤ (2 * mOn + 10) * primUnitBulk cB maxB + (2 * mOn + 1) * maxB ∧
            c.heap ≤ (2 * mOn + 10) * primUnitHeap (cH + 3) maxB + 56 * mOn + 120) := by
    intro e9 c1 c3 c5 c9 hA9 hc1q hc1b hc1s hc1h hc3q hc3b hc3s hc3h hc5q hc5b hc5s hc5h hc9q hc9b hc9s hc9h
    rcases eval_initPos4 hO hC tO S b hFuel1 e9 ekASk bundle.opkB?
        (hA9.get 10 rfl) (hA9.get 13 rfl) (hA9.get 19 rfl) with ⟨m4, hm4_1, hm4_2, hm4_3⟩
    refine ⟨(fun t => ((ekAPk, pos1, pos2, pos3, t.1), t.2.1, t.2.2)) <$> m4,
      by simp [← hm4_1, map_eq_bind_pure_comp], ?_, by rw [hm4_3, Functor.map_map]⟩
    intro t ht; rw [MonadAttach.support_map] at ht
    rcases ht with ⟨⟨pos4?, e10, c10⟩, hMem4, rfl⟩
    obtain ⟨he10Keep, he1024, hc10q, hc10Cost⟩ := hm4_2 _ hMem4
    have hK : ∀ {v : FVar} {val : FVal}, v ≠ 17 → v ≠ 24 → e9 v = val → e10 v = val :=
      fun h17 h24 hv => (he10Keep _ h17 h24).trans hv
    refine ⟨.cons (hK (by decide) (by decide) (hA9.get 0 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 1 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 4 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 6 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 8 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 9 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 10 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 11 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 12 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 14 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 15 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 16 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 18 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 19 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 20 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 21 rfl)) (.cons (hK (by decide) (by decide) (hA9.get 22 rfl))
      (.cons (hK (by decide) (by decide) (hA9.get 23 rfl)) (.cons he1024 .nil)))))))))))))))))), ?_, ?_⟩
    · simp only [fcost_add_q_eq, hc1q, hc3q, hc5q, hc9q, Nat.zero_add]
      have h4m := Nat.le_trans hc4q (Nat.add_le_add_right hSt.spk_len_on 1)
      exact Nat.le_trans (Nat.add_le_add hc2q (Nat.add_le_add h4m (Nat.add_le_add hc6q
        (Nat.add_le_add hc7q (Nat.add_le_add hc8q hc10q)))))
        (linLe_sound [mOn] (1 + (lv 0 + 1 + (2 + (2 + (2 + 2))))) (lv 0 + 10) rfl)
    · intro maxB hShort hMax hInv hBun hU1 hU2 hEk32
      have hEkB := le_maxB_of_le_32 hEk32 hMax
      have hEkPkB := le_maxB_of_le_2pow14 (shortAns_x25519Base_len (hShort _ _ hEkMem)) hMax
      have hSkB : spkSk.length ≤ maxB := by
        rcases hSkSrc with rfl | ⟨e, he, rfl⟩ | ⟨p, hp, rfl⟩
        · exact Nat.zero_le _
        · exact (hInv.spk_bytes e he).1
        · exact (hInv.advKeyPows_bytes p hp).1
      obtain ⟨hc2s, hc2b, hc2h⟩ := hc2Cost hMax hEkB
      obtain ⟨hc4s, hc4b, hc4h⟩ := hc4Cost hShort hMax hBun.2.1
        (fun e he => (hInv.spk_bytes e he).2.1) (fun p hp => (hInv.advKeyPows_bytes p hp).2)
      obtain ⟨hP1B, hc6s, hc6b, hc6h⟩ := hc6Cost hShort hMax hU1 hSkB hU2 hBun.2.1
      obtain ⟨hP2B, hc7s, hc7b, hc7h⟩ := hc7Cost hShort hMax hEkB hBun.1
      obtain ⟨hP3B, hc8s, hc8b, hc8h⟩ := hc8Cost hShort hMax hEkB hBun.2.1
      obtain ⟨hP4B, hc10s, hc10b, hc10h⟩ := hc10Cost hShort hMax hEkB hBun.2.2.2.1
      have hLLe : vs.st.inner.fg.base.spkBundles.length + vs.st.inner.fg.advKeyPows.length + 1 ≤ 2 * mOn + 1 := by
        rw [Nat.two_mul]; exact Nat.add_le_add_right (Nat.add_le_add hSt.spk_len_on hSt.advKeyPows_len) 1
      have h2s' := Nat.le_trans hc2s (primUnitStep_mono (Nat.le_add_right cS 2))
      have h2h' := Nat.le_trans hc2h (primUnitHeap_mono (Nat.le_add_right cH 3))
      have h4s' := Nat.le_trans hc4s (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLLe) 29)
      have h4b' := Nat.le_trans hc4b (Nat.mul_le_mul_right _ hLLe)
      have h4h' := Nat.le_trans hc4h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLLe) 24)
      simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_heap_eq,
        hc1b, hc1h, hc3b, hc3h, hc5b, hc5h, hc9b, Nat.zero_add]
      refine ⟨hEkPkB, hP1B, hP2B, hP3B, hP4B, ?_, ?_, ?_⟩
      · have hL := Nat.add_le_add hc1s (Nat.add_le_add h2s' (Nat.add_le_add hc3s (Nat.add_le_add h4s'
          (Nat.add_le_add hc5s (Nat.add_le_add hc6s (Nat.add_le_add hc7s (Nat.add_le_add hc8s
          (Nat.add_le_add hc9s hc10s))))))))
        rw [Nat.mul_add (2 * mOn + 1), Nat.add_mul (2 * mOn) 1, Nat.add_mul (2 * mOn) 1 28, Nat.one_mul,
          Nat.one_mul, Nat.mul_assoc 2 mOn, Nat.mul_right_comm 2 mOn 28] at hL
        rw [Nat.add_mul (2 * mOn) 10, Nat.mul_assoc 2 mOn]
        exact Nat.le_trans hL (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn]
          (15 + (lv 1 + (2 + (ls 2 0 + lv 1 + (ls 56 2 + 28) + 29 + (2 + (ls 2 1 + 38 + (ls 2 1 + 3 + (ls 2 1 + 3 + (3 + (ls 2 1 + 7))))))))))
          (ls 2 0 + ls 10 1 + ls 56 2 + 170) rfl)
      · have hL := Nat.add_le_add hc2b (Nat.add_le_add h4b' (Nat.add_le_add hc6b (Nat.add_le_add hc7b (Nat.add_le_add hc8b hc10b))))
        rw [Nat.mul_add (2 * mOn + 1), Nat.add_mul (2 * mOn) 1, Nat.one_mul, Nat.mul_assoc 2 mOn] at hL
        rw [Nat.add_mul (2 * mOn) 10, Nat.mul_assoc 2 mOn]
        exact Nat.le_trans hL (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, (2 * mOn + 1) * maxB]
          (lv 1 + (ls 2 0 + lv 1 + lv 2 + (ls 2 1 + (ls 2 1 + (ls 2 1 + ls 2 1)))))
          (ls 2 0 + ls 10 1 + lv 2) rfl)
      · have hL := Nat.add_le_add h2h' (Nat.add_le_add h4h' (Nat.add_le_add hc6h (Nat.add_le_add hc7h
          (Nat.add_le_add hc8h (Nat.add_le_add hc9h hc10h)))))
        rw [Nat.mul_add (2 * mOn + 1), Nat.add_mul (2 * mOn) 1, Nat.add_mul (2 * mOn) 1 28, Nat.one_mul,
          Nat.one_mul, Nat.mul_assoc 2 mOn, Nat.mul_right_comm 2 mOn 28] at hL
        rw [Nat.add_mul (2 * mOn) 10, Nat.mul_assoc 2 mOn]
        exact Nat.le_trans hL (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn]
          (lv 1 + (ls 2 0 + lv 1 + (ls 56 2 + 28) + 24 + (ls 2 1 + 32 + (ls 2 1 + (ls 2 1 + (6 + (ls 2 1 + 4)))))))
          (ls 2 0 + ls 10 1 + ls 56 2 + 120) rfl)
  cases hOpk : bundle.opkB? with
  | none =>
    simp only [hOpk] at hFinish
    refine evalOk_peel (n := 3) (hA8.rebind 10 (.tagged 0 .unit) (by rw [hA8.get 10 rfl, hOpk]; rfl)) rfl fun e9 hA9 => by
      refine hFinish (.cons (hA9.get 0 rfl) (.cons (hA9.get 1 rfl) (.cons (hA9.get 4 rfl) (.cons (hA9.get 6 rfl)
        (.cons (hA9.get 8 rfl) (.cons (hA9.get 9 rfl) (.cons (hA9.get 10 rfl)
        (.cons (hA9.get 11 rfl) (.cons (hA9.get 12 rfl) (.cons (hA9.get 13 rfl) (.cons (hA9.get 14 rfl)
        (.cons (hA9.get 15 rfl) (.cons (hA9.get 16 rfl) (.cons (hA9.get 18 rfl)
        (.cons (hA9.get 19 rfl) (.cons (hA9.get 20 rfl) (.cons (hA9.get 21 rfl)
        (.cons (hA9.get 22 rfl) (.cons (hA9.get 23 rfl) .nil)))))))))))))))))))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals rfl
  | some p =>
    simp only [hOpk] at hFinish
    refine evalOk_peel (n := 3) (hA8.rebind 10 (.tagged 1 (.tuple [.nat p.1.toNat, .bytes p.2]))
        (by rw [hA8.get 10 rfl, hOpk]; rfl)) rfl fun e9 hA9 => by
      refine hFinish (.cons (hA9.get 0 rfl) (.cons (hA9.get 1 rfl) (.cons (hA9.get 4 rfl) (.cons (hA9.get 6 rfl)
        (.cons (hA9.get 8 rfl) (.cons (hA9.get 9 rfl) (.cons (hA9.get 10 rfl)
        (.cons (hA9.get 11 rfl) (.cons (hA9.get 12 rfl) (.cons (hA9.get 13 rfl) (.cons (hA9.get 14 rfl)
        (.cons (hA9.get 15 rfl) (.cons (hA9.get 16 rfl) (.cons (hA9.get 18 rfl)
        (.cons (hA9.get 19 rfl) (.cons (hA9.get 20 rfl) (.cons (hA9.get 21 rfl)
        (.cons (hA9.get 22 rfl) (.cons (hA9.get 23 rfl) .nil)))))))))))))))))))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals rfl

/-! ## 3. Main Theorem: `eval_sigInitiateFinishFn` -/

theorem eval_sigInitiateFinishFn {S : Setup}
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH)
    (hDdh : DdhCostBounded qCostDdh cS cB cH)
    (tO : Nat) (b : QueryBudget) {mOn mOff fuel : Nat}
    (hFuel : mOff + mOn + 4 ≤ fuel)
    (vs : SigVMState S) (hSt : SigVMStructInv S mOn mOff vs)
    (sid : SessionId S) (hNotMem : sid ∉ vs.st.inner.fg.base.sessions.map (·.sid))
    (u : Nat) (uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (peer? : Option (Nat × PrincipalEntry))
    (ekASk ss kemCt : Bytes) :
    EvalOk oracleSem (sigFProg tO S b) fuel sigInitiateFinishFn.body
      (mkCalleeEnv [sigVMStateToFVal vs, sessionIdToFVal sid, prinEntryToFVal u uEntry,
        preKeyBundleToFVal bundle, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?,
        .tuple [.bytes ekASk, .bytes ss, .bytes kemCt]])
      (sigInitiateFinishSpec emitPrim emitDdh vs sid uEntry bundle peer? ekASk ss kemCt)
      (fun r e' c =>
        e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
        r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
        r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
        SigVMStructInv S (mOn + 1) mOff r.1 ∧
        c.q ≤ 9 * mOn + 4 * (mOff + mOn) + 10 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
          uEntry.secIKA0.length ≤ maxB → uEntry.ikAPk.length ≤ maxB →
          ekASk.length ≤ 32 → ss.length ≤ 2 ^ 14 → kemCt.length ≤ maxB →
          SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
          c.steps ≤ (10 * mOn + 10) * primUnitStep (cS + 2) maxB + 151 * mOn +
              (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 560 ∧
          c.bulk ≤ (10 * mOn + 10) * primUnitBulk cB maxB + (9 * mOn + 1) * maxB +
              (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 100 ∧
          c.heap ≤ (10 * mOn + 10) * primUnitHeap (cH + 3) maxB + 151 * mOn +
              (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 650)) := by
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 1 (mOff + mOn + 3)) hFuel)
  have hFuel' : mOff + mOn + 3 ≤ fuel' := Nat.le_of_succ_le_succ hFuel
  have hFuelOn : mOn + 2 ≤ fuel' := Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (nat_le_ble rfl)) hFuel'
  have hFuelFgL : vs.st.inner.fg.fgL.length + 3 ≤ fuel' := by
    rw [hSt.shadow.listRel.fgL_length]; exact Nat.le_trans (Nat.add_le_add_right hSt.fgCtr_le 3) hFuel'
  have hFuelResp : vs.st.inner.fg.base.respSessions.length + 3 ≤ fuel' :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans hSt.resp_len_on (Nat.le_add_left mOn mOff)) 3) hFuel'
  have hSpecSplit : sigInitiateFinishSpec emitPrim emitDdh vs sid uEntry bundle peer? ekASk ss kemCt =
      (initPart1Spec emitPrim vs uEntry bundle ekASk >>= fun p => do
        let (drKeyReal, fgL', fgSess', fgCtr') ← sigFgPatchOnlineSpec emitDdh
          p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ss vs.st.inner.fg.fgL vs.fgSess vs.fgCtr
        let hdr : HandshakeHdr := {
          ikAPk := uEntry.ikAPk, ekAPk := p.1, spkId := bundle.spkId,
          opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
        let sessEntry : KeyIndInitiatorEntry S := {
          sid := sid, honestPeer := initHonestPeer peer?, peerIkPk := bundle.ikB,
          peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
          peerPqspkPk := bundle.pqspkB, spkHonest := false, opkHonest := false,
          pqspkHonest := false, ekASk := ekASk, fresh := initFresh peer?,
          drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
        let partner? ← findPartnerSpec emitPrim PartnerFields.ofResp
          vs.st.inner.fg.base.respSessions (PartnerFields.ofInit sessEntry)
        (match partner? with
          | some q => pure q.drKeyRand
          | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
          let sess' := { sessEntry with drKeyRand := drKeyRand } :: vs.st.inner.fg.base.sessions
          let base' := { vs.st.inner.fg.base with sessions := sess' }
          let fg' := { vs.st.inner.fg with base := base', fgL := fgL' }
          let vs' : SigVMState S := {
            st := { vs.st with inner := { vs.st.inner with fg := fg' } }
            roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' }
          pure (vs', initResp drKeyReal hdr peer?)) := by
    simp only [sigInitiateFinishSpec, initPart1Spec, bind_assoc, pure_bind]
    congr 1; funext ekAPk; congr 1; funext spkSk; congr 1; funext pos1
    congr 1; funext dh2; congr 1; funext pos2; congr 1; funext dh3; congr 1; funext pos3
    congr 1; funext pos4?; congr 1; funext r; rcases r with ⟨drKeyReal, fgL', fgSess', fgCtr'⟩
    congr 1; funext partner?; cases partner? <;> simp
  rw [hSpecSplit]
  change EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (.seq initPart1Stmt _) _ _ _
  refine evalOk_seq_k (eval_initPart1 hO hC tO b hFuelOn vs hSt sid u uEntry bundle peer? ekASk ss kemCt)
    fun ⟨ekAPk, pos1, pos2, pos3, pos4?⟩ e1 c1 ⟨hA1, h1q, h1Cost⟩ => ?_
  refine evalOk_peel (n := 3) hA1 rfl fun e2 hA2 => ?_
  refine evalOk_seq_k (evalOk_with_support (eval_call_fgPatchOnline_sig hO hDdh tO S b
      13 20 22 23 24 14 13 25 17 e2 pos1 pos2 pos3 pos4? ss vs.st.inner.fg.fgL vs.fgSess vs.fgCtr
      (hA2.get 20 rfl) (hA2.get 22 rfl) (hA2.get 23 rfl) (hA2.get 24 rfl) (hA2.get 14 rfl)
      (hA2.get 13 rfl) (hA2.get 25 rfl) (hA2.get 17 rfl) hFuelFgL))
    fun ⟨drKeyReal, fgL', fgSess', fgCtr'⟩ e3 c3 ⟨hFgMem, he3Eq, _, hL2, hL3, hShFn, hFgBytes,
      hc3q, hc3s, hc3b, hc3h⟩ => ?_
  subst he3Eq
  have hCtrGe := fgPatchOnline_ctr_ge hFgMem
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := initHonestPeer peer?, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := false, opkHonest := false,
    pqspkHonest := false, ekASk := ekASk, fresh := initFresh peer?,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  let vsPatch : SigVMState S := {
    st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with fgL := fgL' } } }
    roTree := vs.roTree, fgSess := fgSess', fgCtr := fgCtr' }
  refine evalOk_peel (n := 7) (hA2.update 13 (.tuple [drKeyToFVal drKeyReal, .list (fgL'.map fgPatchEntryToFVal),
      .list (fgSess'.map fgSessEntryToFVal), .nat fgCtr'])) rfl fun e3a hA3a => ?_
  have hA3b : EnvAgrees e3a [(0, sigVMStateToFVal vsPatch), (1, sessionIdToFVal sid),
      (4, optToFVal (fun p => prinEntryToFVal p.1 p.2) peer?), (6, .bytes bundle.ikB),
      (8, .nat bundle.spkId.toNat), (9, .bytes bundle.spkB),
      (10, optToFVal (fun p => .tuple [.nat p.1.toNat, .bytes p.2]) bundle.opkB?),
      (11, .nat bundle.pqspkId.toNat), (12, .bytes bundle.pqspkB), (14, drKeyToFVal drKeyReal),
      (15, .bytes kemCt), (16, .bytes ekAPk), (18, .nat 1), (19, .bool bundle.opkB?.isSome),
      (21, .bytes uEntry.ikAPk)] :=
    .cons (by rw [hA3a.get 0 rfl]; dsimp only [sigVMStateToFVal, vsPatch, List.set])
    (.cons (hA3a.get 1 rfl) (.cons (hA3a.get 4 rfl) (.cons (hA3a.get 6 rfl) (.cons (hA3a.get 8 rfl)
    (.cons (hA3a.get 9 rfl) (.cons (hA3a.get 10 rfl) (.cons (hA3a.get 11 rfl) (.cons (hA3a.get 12 rfl)
    (.cons (hA3a.get 14 rfl) (.cons (hA3a.get 15 rfl) (.cons (hA3a.get 16 rfl) (.cons (hA3a.get 18 rfl)
    (.cons (hA3a.get 19 rfl) (.cons (hA3a.get 21 rfl) .nil))))))))))))))
  have hAfterMid : ∀ {e4 : FEnv} {c2 c3a c4 : FCost},
      EnvAgrees e4 [(0, sigVMStateToFVal vsPatch), (14, drKeyToFVal drKeyReal),
        (18, .nat 1), (19, .bool peer?.isSome), (22, initSessToFVal sessEntry),
        (24, handshakeHdrToFVal hdr), (25, .list (vs.st.inner.fg.base.respSessions.map respSessToFVal))] →
      c2.q = 0 → c2.bulk = 0 → c2.steps ≤ 3 → c2.heap = 0 →
      c3a.q = 0 → c3a.bulk ≤ 60 → c3a.steps ≤ 7 → c3a.heap ≤ 66 →
      c4.q = 0 → c4.bulk = 0 → c4.steps ≤ 47 → c4.heap ≤ 64 →
      EvalOk oracleSem (sigFProg tO S b) (fuel' + 1) (seqList [
        .call 25 idFindPartner [25, 22], .getTag 17 25, .natOp 17 .eq 17 18,
        .ifTrue 17 (seqList [.getPay 25 25, .getField 25 25 10]) (.call 25 (cryptoBaseId + idSampleDRKey96) []),
        .setField 22 22 10 25, .getField 25 0 4, .mkCons 25 22 25, .setField 0 0 4 25,
        .ifTrue 19 (seqList [.mkTag 25 5 24, .mkTuple 0 [0, 25]])
          (seqList [.mkTuple 25 [14, 24], .mkTag 25 6 25, .mkTuple 0 [0, 25]])]) e4
        (do let partner? ← findPartnerSpec emitPrim PartnerFields.ofResp vs.st.inner.fg.base.respSessions
              (PartnerFields.ofInit sessEntry)
            (match partner? with | some q => pure q.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
              let sess' := { sessEntry with drKeyRand := drKeyRand } :: vs.st.inner.fg.base.sessions
              let base' := { vs.st.inner.fg.base with sessions := sess' }
              let fg' := { vs.st.inner.fg with base := base', fgL := fgL' }
              let vs' : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := fg' } }, fgSess := fgSess', fgCtr := fgCtr' }
              pure (vs', initResp drKeyReal hdr peer?))
        (fun r e' cw =>
          let c := (c1 + (c2 + (c3 + (c3a + (c4 + cw)))))
          e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
          r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
          r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
          SigVMStructInv S (mOn + 1) mOff r.1 ∧
          c.q ≤ 9 * mOn + 4 * (mOff + mOn) + 10 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
            uEntry.secIKA0.length ≤ maxB → uEntry.ikAPk.length ≤ maxB →
            ekASk.length ≤ 32 → ss.length ≤ 2 ^ 14 → kemCt.length ≤ maxB →
            SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
            c.steps ≤ (10 * mOn + 10) * primUnitStep (cS + 2) maxB + 151 * mOn +
                (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 560 ∧
            c.bulk ≤ (10 * mOn + 10) * primUnitBulk cB maxB + (9 * mOn + 1) * maxB +
                (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 100 ∧
            c.heap ≤ (10 * mOn + 10) * primUnitHeap (cH + 3) maxB + 151 * mOn +
                (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 650)) := by
    intro e4 c2 c3a c4 hA4 hc2q hc2b hc2s hc2h hc3aq hc3ab hc3as hc3ah hc4q hc4b hc4s hc4h
    dsimp only [seqList]
    refine evalOk_seq_k (eval_call_findPartner_sig hO hC tO S b respSessToFVal PartnerFields.ofResp
        hasPartnerFields_resp vs.st.inner.fg.base.respSessions (hasPartnerFields_init sessEntry)
        25 25 22 e4 (hA4.get 25 rfl) (hA4.get 22 rfl) hFuelResp)
      fun partner? e5 c5 ⟨he5Eq, hPartMem, hc5q, hc5Cost⟩ => ?_
    subst he5Eq
    have hA5 := hA4.update 25 (optToFVal respSessToFVal partner?)
    have hAfterChoose : ∀ {e6 : FEnv} {c6 : FCost},
        EnvAgrees e6 [(0, sigVMStateToFVal vsPatch), (14, drKeyToFVal drKeyReal),
          (17, .bool partner?.isSome), (19, .bool peer?.isSome), (22, initSessToFVal sessEntry),
          (24, handshakeHdrToFVal hdr), (25, optToFVal respSessToFVal partner?)] →
        c6.q = 0 → c6.bulk = 0 → c6.steps ≤ 2 → c6.heap ≤ 4 →
        EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
          (.seq (.ifTrue 17 (seqList [.getPay 25 25, .getField 25 25 10]) (.call 25 (cryptoBaseId + idSampleDRKey96) []))
            (seqList [.setField 22 22 10 25, .getField 25 0 4, .mkCons 25 22 25, .setField 0 0 4 25,
              .ifTrue 19 (seqList [.mkTag 25 5 24, .mkTuple 0 [0, 25]])
                (seqList [.mkTuple 25 [14, 24], .mkTag 25 6 25, .mkTuple 0 [0, 25]])])) e6
          ((match partner? with | some q => pure q.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
            let sess' := { sessEntry with drKeyRand := drKeyRand } :: vs.st.inner.fg.base.sessions
            let base' := { vs.st.inner.fg.base with sessions := sess' }
            let fg' := { vs.st.inner.fg with base := base', fgL := fgL' }
            let vs' : SigVMState S := { vs with st := { vs.st with inner := { vs.st.inner with fg := fg' } }, fgSess := fgSess', fgCtr := fgCtr' }
            pure (vs', initResp drKeyReal hdr peer?))
          (fun r e' cw =>
            let c := (c1 + (c2 + (c3 + (c3a + (c4 + (c5 + (c6 + cw)))))))
            e' 0 = .tuple [sigVMStateToFVal r.1, keyIndRespToFVal r.2] ∧
            r.1.st.inner.targetParty = vs.st.inner.targetParty ∧
            r.1.st.inner.signBudget = vs.st.inner.signBudget ∧
            SigVMStructInv S (mOn + 1) mOff r.1 ∧
            c.q ≤ 9 * mOn + 4 * (mOff + mOn) + 10 ∧
            (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
              SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
              uEntry.secIKA0.length ≤ maxB → uEntry.ikAPk.length ≤ maxB →
              ekASk.length ≤ 32 → ss.length ≤ 2 ^ 14 → kemCt.length ≤ maxB →
              SigVMInv S (mOn + 1) mOff maxB r.1 ∧ respBytesLe maxB r.2 ∧
              c.steps ≤ (10 * mOn + 10) * primUnitStep (cS + 2) maxB + 151 * mOn +
                  (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 560 ∧
              c.bulk ≤ (10 * mOn + 10) * primUnitBulk cB maxB + (9 * mOn + 1) * maxB +
                  (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 100 ∧
              c.heap ≤ (10 * mOn + 10) * primUnitHeap (cH + 3) maxB + 151 * mOn +
                  (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 650)) := by
      intro e6 c6 hA6 hc6q hc6b hc6s hc6h
      have hChoose : EvalOk oracleSem (sigFProg tO S b) (fuel' + 1)
          (.ifTrue 17 (seqList [.getPay 25 25, .getField 25 25 10]) (.call 25 (cryptoBaseId + idSampleDRKey96) [])) e6
          (match partner? with | some q => pure q.drKeyRand | none => sampleDRKey96VM (W := W))
          (fun drKeyRand e7 c7 => EnvAgrees e7 [(0, sigVMStateToFVal vsPatch), (14, drKeyToFVal drKeyReal),
              (19, .bool peer?.isSome), (22, initSessToFVal sessEntry), (24, handshakeHdrToFVal hdr),
              (25, drKeyToFVal drKeyRand)] ∧
            c7.q = 0 ∧ c7.bulk = 0 ∧ c7.steps ≤ 113 ∧ c7.heap ≤ 116 ∧
            (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → SigVMInv S mOn mOff maxB vs →
              drKeyRand.rootKey.length ≤ maxB ∧ drKeyRand.chainKey.length ≤ maxB ∧ drKeyRand.pqrKey.length ≤ maxB)) := by
        cases hP : partner? with
        | some p =>
          have hpMem := hPartMem p hP
          refine EvalOk.ifTrue_true (by rw [hA6.get 17 rfl, hP]; rfl)
            (evalOk_block (hA6.rebind 25 (.tagged 1 (respSessToFVal p)) (by rw [hA6.get 25 rfl, hP]; rfl)) rfl rfl fun e7 hA7 => by
              simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, Nat.add_zero]
              exact ⟨.cons (hA7.get 0 rfl) (.cons (hA7.get 14 rfl) (.cons (hA7.get 19 rfl)
                (.cons (hA7.get 22 rfl) (.cons (hA7.get 24 rfl) (.cons (hA7.get 25 rfl) .nil))))),
                trivial, trivial, nat_le_ble rfl, nat_le_ble rfl,
                fun _ hInv => let hb := hInv.resp_bytes p hpMem
                  ⟨hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩)
        | none =>
          refine EvalOk.ifTrue_false (by rw [hA6.get 17 rfl, hP]; rfl)
            ((eval_call_sampleDRKey96_sig tO S b 25 e6).conseq rfl fun dk e7 c7 ⟨he7Eq, hR, hC', hP', hc7q, hc7b, hc7s, hc7h⟩ => by
              subst he7Eq; have hA7 := hA6.update 25 (drKeyToFVal dk)
              simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq, hc7q, hc7b, Nat.zero_add]
              exact ⟨.cons (hA7.get 0 rfl) (.cons (hA7.get 14 rfl) (.cons (hA7.get 19 rfl)
                (.cons (hA7.get 22 rfl) (.cons (hA7.get 24 rfl) (.cons (hA7.get 25 rfl) .nil))))),
                trivial, trivial, Nat.le_trans (Nat.add_le_add_left hc7s 1) (nat_le_ble rfl), hc7h,
                fun hMax _ => ⟨le_maxB_of_le_32 (Nat.le_of_eq hR) hMax,
                  le_maxB_of_le_32 (Nat.le_of_eq hC') hMax, le_maxB_of_le_32 (Nat.le_of_eq hP') hMax⟩⟩)
      refine evalOk_seq_k hChoose fun drKeyRand e7 c7 ⟨hA7, hc7q, hc7b, hc7s, hc7h, hRandB⟩ => ?_
      let sessFinal : KeyIndInitiatorEntry S := { sessEntry with drKeyRand := drKeyRand }
      let vsFinal : SigVMState S := { vs with
        st := { vs.st with inner := { vs.st.inner with fg := { vs.st.inner.fg with
          base := { vs.st.inner.fg.base with sessions := sessFinal :: vs.st.inner.fg.base.sessions },
          fgL := fgL' } } },
        fgSess := fgSess', fgCtr := fgCtr' }
      have hSh' := hShFn vs.st.inner.fg.rawRoCache vs.roTree hSt.shadow
      have hRoVal' : vs.roTree.AllKV (fun _ v => ∃ ctr dk, v = SigEvalBase.roTreeValToFVal (ctr, dk) ∧ ctr ≤ fgCtr') :=
        allKV_mono hSt.roVal_form fun _ _ ⟨ctr, dk, hv, hCtr⟩ => ⟨ctr, dk, hv, Nat.le_trans hCtr hCtrGe⟩
      have hSt' := sigInitFinish_struct vs hSt fgL' fgSess' fgCtr' hSh' hL2 hL3 hRoVal' sessFinal hNotMem
      have hFinish8 : ∀ {e8 : FEnv} {c8 : FCost},
          e8 0 = .tuple [sigVMStateToFVal vsFinal, keyIndRespToFVal (initResp drKeyReal hdr peer?)] →
          c8.q = 0 → c8.bulk ≤ 33 → c8.steps ≤ 12 → c8.heap ≤ 54 →
          let c := (c1 + (c2 + (c3 + (c3a + (c4 + (c5 + (c6 + (c7 + c8))))))))
          e8 0 = .tuple [sigVMStateToFVal vsFinal, keyIndRespToFVal (initResp drKeyReal hdr peer?)] ∧
          vsFinal.st.inner.targetParty = vs.st.inner.targetParty ∧
          vsFinal.st.inner.signBudget = vs.st.inner.signBudget ∧
          SigVMStructInv S (mOn + 1) mOff vsFinal ∧
          c.q ≤ 9 * mOn + 4 * (mOff + mOn) + 10 ∧
          (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
            SigVMInv S mOn mOff maxB vs → bundleBytesLe maxB bundle →
            uEntry.secIKA0.length ≤ maxB → uEntry.ikAPk.length ≤ maxB →
            ekASk.length ≤ 32 → ss.length ≤ 2 ^ 14 → kemCt.length ≤ maxB →
            SigVMInv S (mOn + 1) mOff maxB vsFinal ∧ respBytesLe maxB (initResp drKeyReal hdr peer?) ∧
            c.steps ≤ (10 * mOn + 10) * primUnitStep (cS + 2) maxB + 151 * mOn +
                (mOff + mOn) * (4 * ddhUnitStep cS + 68) + 560 ∧
            c.bulk ≤ (10 * mOn + 10) * primUnitBulk cB maxB + (9 * mOn + 1) * maxB +
                (mOff + mOn) * (4 * ddhUnitBulk cB + 278528) + 100 ∧
            c.heap ≤ (10 * mOn + 10) * primUnitHeap (cH + 3) maxB + 151 * mOn +
                (mOff + mOn) * (4 * ddhUnitHeap cH + 34) + 650) := by
        intro e8 c8 he80 hc8q hc8b hc8s hc8h
        simp only [fcost_add_steps_eq, fcost_add_bulk_eq, fcost_add_q_eq, fcost_add_heap_eq,
          hc2q, hc2b, hc2h, hc3aq, hc4q, hc6q, hc7q, hc8q, hc4b, hc6b, hc7b, Nat.zero_add, Nat.add_zero]
        refine ⟨he80, rfl, rfl, hSt', ?_, fun {maxB} hShort hMax hInv hBun hU1 hU2 hEk32 hSs14 hKemB => ?_⟩
        · have h3m : c3.q ≤ 4 * (mOff + mOn) := by rw [hSt.shadow.listRel.fgL_length] at hc3q; exact Nat.le_trans hc3q (Nat.mul_le_mul_left 4 hSt.fgCtr_le)
          have h5m : c5.q ≤ 8 * mOn := Nat.le_trans hc5q (Nat.mul_le_mul_left 8 hSt.resp_len_on)
          exact Nat.le_trans (Nat.add_le_add h1q (Nat.add_le_add h3m h5m))
            (linLe_sound [mOn, mOff + mOn] (lv 0 + 10 + (ls 4 1 + ls 8 0)) (ls 9 0 + ls 4 1 + 10) rfl)
        · obtain ⟨hEkPkB, hPos1B, hPos2B, hPos3B, hPos4B, h1s, h1b, h1h⟩ := h1Cost hShort hMax hInv hBun hU1 hU2 hEk32
          have hSsB := le_maxB_of_le_2pow14 hSs14 hMax
          obtain ⟨hFgLB', hReal1, hReal2, hReal3⟩ := hFgBytes (le_maxB_of_le_32 (Nat.le_refl 32) hMax)
            hPos1B hPos2B hPos3B hPos4B hSs14 hSsB hInv.fgL_bytes
          have hOpkPB : ∀ pk, sessEntry.peerOpkPk? = some pk → pk.length ≤ maxB := fun pk hpk => by
            rcases Option.map_eq_some_iff.mp hpk with ⟨p, hp, rfl⟩; exact hBun.2.2.2.1 p hp
          obtain ⟨h5s, h5b, h5h⟩ := hc5Cost hShort hMax ⟨hBun.1, hBun.2.1, hOpkPB, hBun.2.2.2.2.1, hU2, hEkPkB, hKemB⟩
            (fun r hr => partnerFields_resp_bytesLe hInv hr)
          obtain ⟨hRand1, hRand2, hRand3⟩ := hRandB hMax hInv
          have hRoValB : vs.roTree.AllKV (fun _ v => ∃ ctr dk, v = SigEvalBase.roTreeValToFVal (ctr, dk) ∧
              ctr ≤ fgCtr' ∧ dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB) :=
            allKV_mono hInv.roVal_le fun _ _ ⟨ctr, dk, hv, hCtr, h1, h2, h3⟩ => ⟨ctr, dk, hv, Nat.le_trans hCtr hCtrGe, h1, h2, h3⟩
          have hFgLen : vs.st.inner.fg.fgL.length ≤ mOff + mOn := by rw [hSt.shadow.listRel.fgL_length]; exact hSt.fgCtr_le
          have hCapB := fgMatchBulkCap_le_of_bytesLe hPos1B hPos2B hPos3B hPos4B hSs14
          have h3s' := Nat.le_trans hc3s (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLen) 170)
          have h3b' := Nat.le_trans hc3b (Nat.mul_le_mul hFgLen (Nat.add_le_add_left hCapB _))
          have h3h' := Nat.le_trans hc3h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hFgLen) 160)
          have h5s' := Nat.le_trans h5s (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.resp_len_on) 16)
          have h5b' := Nat.le_trans h5b (Nat.mul_le_mul_right _ hSt.resp_len_on)
          have h5h' := Nat.le_trans h5h (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSt.resp_len_on) 12)
          refine ⟨SigVMInv.ofStruct hSt' hInv.roKey_le hRoValB hFgLB' hInv.prin_bytes hInv.spk_bytes hInv.opk_bytes
              (fun s hs => (List.mem_cons.mp hs).elim (fun h => h ▸ ⟨hBun.1, hBun.2.1, hOpkPB, hBun.2.2.2.2.1,
                hU2, hEkPkB, hKemB, hReal1, hReal2, hReal3, hRand1, hRand2, hRand3⟩) (hInv.sess_bytes s))
              hInv.resp_bytes hInv.seenKyber_lt hInv.advKeyPows_bytes hInv.targetPk_le hInv.forgery_bytes,
            by cases peer? <;> simp only [initResp, respBytesLe]; exact ⟨hReal1, hReal2, hReal3, hU2, hEkPkB, hKemB⟩; exact ⟨hU2, hEkPkB, hKemB⟩,
            ?_, ?_, ?_⟩
          · have hL := Nat.add_le_add h1s (Nat.add_le_add hc2s (Nat.add_le_add h3s' (Nat.add_le_add hc3as (Nat.add_le_add hc4s
              (Nat.add_le_add h5s' (Nat.add_le_add hc6s (Nat.add_le_add hc7s hc8s)))))))
            rw [Nat.add_mul (2 * mOn) 10, Nat.mul_assoc 2 mOn, Nat.mul_add mOn, ← Nat.mul_assoc mOn 8, Nat.mul_comm mOn 8, Nat.mul_assoc 8 mOn, Nat.mul_comm mOn 95] at hL
            rw [Nat.add_mul (10 * mOn) 10, Nat.mul_assoc 10 mOn]
            exact Nat.le_trans hL (linLe_sound [mOn * primUnitStep (cS + 2) maxB, primUnitStep (cS + 2) maxB, mOn, (mOff + mOn) * (4 * ddhUnitStep cS + 68)]
              (ls 2 0 + ls 10 1 + ls 56 2 + 170 + (3 + (lv 3 + 170 + (7 + (47 + (ls 8 0 + ls 95 2 + 16 + (2 + (113 + 12))))))))
              (ls 10 0 + ls 10 1 + ls 151 2 + lv 3 + 560) rfl)
          · have hL := Nat.add_le_add h1b (Nat.add_le_add h3b' (Nat.add_le_add hc3ab (Nat.add_le_add h5b' hc8b)))
            rw [Nat.add_mul (2 * mOn) 10, Nat.mul_assoc 2 mOn, Nat.add_mul (2 * mOn) 1, Nat.one_mul, Nat.mul_assoc 2 mOn,
              Nat.mul_add mOn, ← Nat.mul_assoc mOn 8, Nat.mul_comm mOn 8, Nat.mul_assoc 8 mOn, ← Nat.mul_assoc mOn 7, Nat.mul_comm mOn 7, Nat.mul_assoc 7 mOn,
              Nat.add_comm (4 * ddhUnitBulk cB) 278528] at hL
            rw [Nat.add_mul (10 * mOn) 10, Nat.mul_assoc 10 mOn, Nat.add_mul (9 * mOn) 1, Nat.one_mul, Nat.mul_assoc 9 mOn,
              Nat.add_comm (4 * ddhUnitBulk cB) 278528]
            exact Nat.le_trans hL (linLe_sound [mOn * primUnitBulk cB maxB, primUnitBulk cB maxB, mOn * maxB, maxB, (mOff + mOn) * (278528 + 4 * ddhUnitBulk cB)]
              (ls 2 0 + ls 10 1 + (ls 2 2 + lv 3) + (lv 4 + (60 + (ls 8 0 + ls 7 2 + 33))))
              (ls 10 0 + ls 10 1 + (ls 9 2 + lv 3) + lv 4 + 100) rfl)
          · have hL := Nat.add_le_add h1h (Nat.add_le_add h3h' (Nat.add_le_add hc3ah (Nat.add_le_add hc4h
              (Nat.add_le_add h5h' (Nat.add_le_add hc6h (Nat.add_le_add hc7h hc8h))))))
            rw [Nat.add_mul (2 * mOn) 10, Nat.mul_assoc 2 mOn, Nat.mul_add mOn, ← Nat.mul_assoc mOn 8, Nat.mul_comm mOn 8, Nat.mul_assoc 8 mOn, Nat.mul_comm mOn 95] at hL
            rw [Nat.add_mul (10 * mOn) 10, Nat.mul_assoc 10 mOn]
            exact Nat.le_trans hL (linLe_sound [mOn * primUnitHeap (cH + 3) maxB, primUnitHeap (cH + 3) maxB, mOn, (mOff + mOn) * (4 * ddhUnitHeap cH + 34)]
              (ls 2 0 + ls 10 1 + ls 56 2 + 120 + (lv 3 + 160 + (66 + (64 + (ls 8 0 + ls 95 2 + 12 + (4 + (116 + 54)))))))
              (ls 10 0 + ls 10 1 + ls 151 2 + lv 3 + 650) rfl)
      cases hPeer : peer? with
      | none =>
        simp only [hPeer] at hFinish8
        refine evalOk_block (hA7.rebind 19 (.bool false) (by rw [hA7.get 19 rfl, hPeer]; rfl)) rfl rfl fun e8 hA8 => by
          refine hFinish8 (by rw [hA8.get 0 rfl]; dsimp only [sigVMStateToFVal, vsPatch, vsFinal, sessEntry, sessFinal, initSessToFVal, initResp, keyIndRespToFVal, List.set]; rfl)
            ?_ ?_ ?_ ?_
          all_goals first | rfl | exact nat_le_ble rfl
      | some p =>
        simp only [hPeer] at hFinish8
        refine evalOk_block (hA7.rebind 19 (.bool true) (by rw [hA7.get 19 rfl, hPeer]; rfl)) rfl rfl fun e8 hA8 => by
          refine hFinish8 (by rw [hA8.get 0 rfl]; dsimp only [sigVMStateToFVal, vsPatch, vsFinal, sessEntry, sessFinal, initSessToFVal, initResp, keyIndRespToFVal, List.set]; rfl)
            ?_ ?_ ?_ ?_
          all_goals first | rfl | exact nat_le_ble rfl
    cases hP : partner? with
    | none =>
      simp only [hP] at hA5 hAfterChoose
      refine evalOk_peel (n := 2) (hA5.rebind 25 (.tagged 0 .unit) (by rw [hA5.get 25 rfl]; rfl)) rfl fun e6 hA6 => by
        refine hAfterChoose (.cons (hA6.get 0 rfl) (.cons (hA6.get 14 rfl) (.cons (hA6.get 17 rfl)
          (.cons (hA6.get 19 rfl) (.cons (hA6.get 22 rfl) (.cons (hA6.get 24 rfl)
          (.cons (hA6.get 25 rfl) .nil))))))) ?_ ?_ ?_ ?_
        all_goals rfl
    | some p =>
      simp only [hP] at hA5 hAfterChoose
      refine evalOk_peel (n := 2) (hA5.rebind 25 (.tagged 1 (respSessToFVal p)) (by rw [hA5.get 25 rfl]; rfl)) rfl fun e6 hA6 => by
        refine hAfterChoose (.cons (hA6.get 0 rfl) (.cons (hA6.get 14 rfl) (.cons (hA6.get 17 rfl)
          (.cons (hA6.get 19 rfl) (.cons (hA6.get 22 rfl) (.cons (hA6.get 24 rfl)
          (.cons (hA6.get 25 rfl) .nil))))))) ?_ ?_ ?_ ?_
        all_goals rfl
  have optSplit : ∀ {α : Type} (o : Option α), o = none ∨ ∃ a, o = some a := fun o => by cases o <;> simp
  rcases optSplit bundle.opkB? with hOpk | ⟨op, hOpk⟩
  · rcases optSplit peer? with hPeer | ⟨pe, hPeer⟩
    · refine evalOk_peel (n := 12) (((hA3b.rebind 10 (.tagged 0 .unit) (by rw [hA3b.get 10 rfl, hOpk]; rfl)).rebind 19 (.bool false)
        (by rw [hA3b.get 19 rfl, hOpk]; rfl)).rebind 4 (.tagged 0 .unit) (by rw [hA3b.get 4 rfl, hPeer]; rfl)) rfl fun e4 hA4 => by
        refine hAfterMid (.cons (hA4.get 0 rfl) (.cons (hA4.get 14 rfl) (.cons (hA4.get 18 rfl)
          (.cons (by rw [hA4.get 19 rfl, hPeer]; rfl)
          (.cons (by rw [hA4.get 22 rfl]; dsimp only [sessEntry, hdr, initFresh, initSessToFVal, handshakeHdrToFVal]; rw [hOpk, hPeer]; rfl)
          (.cons (by rw [hA4.get 24 rfl]; dsimp only [hdr, handshakeHdrToFVal]; rw [hOpk]; rfl)
          (.cons (hA4.get 25 rfl) .nil))))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first | rfl | exact nat_le_ble rfl
    · refine evalOk_peel (n := 12) (((hA3b.rebind 10 (.tagged 0 .unit) (by rw [hA3b.get 10 rfl, hOpk]; rfl)).rebind 19 (.bool false)
        (by rw [hA3b.get 19 rfl, hOpk]; rfl)).rebind 4 (.tagged 1 (prinEntryToFVal pe.1 pe.2)) (by rw [hA3b.get 4 rfl, hPeer]; rfl)) rfl fun e4 hA4 => by
        refine hAfterMid (.cons (hA4.get 0 rfl) (.cons (hA4.get 14 rfl) (.cons (hA4.get 18 rfl)
          (.cons (by rw [hA4.get 19 rfl, hPeer]; rfl)
          (.cons (by rw [hA4.get 22 rfl]; dsimp only [sessEntry, hdr, initFresh, initSessToFVal, handshakeHdrToFVal]; rw [hOpk, hPeer]; rfl)
          (.cons (by rw [hA4.get 24 rfl]; dsimp only [hdr, handshakeHdrToFVal]; rw [hOpk]; rfl)
          (.cons (hA4.get 25 rfl) .nil))))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first | rfl | exact nat_le_ble rfl
  · rcases optSplit peer? with hPeer | ⟨pe, hPeer⟩
    · refine evalOk_peel (n := 12) (((hA3b.rebind 10 (.tagged 1 (.tuple [.nat op.1.toNat, .bytes op.2])) (by rw [hA3b.get 10 rfl, hOpk]; rfl)).rebind 19 (.bool true)
        (by rw [hA3b.get 19 rfl, hOpk]; rfl)).rebind 4 (.tagged 0 .unit) (by rw [hA3b.get 4 rfl, hPeer]; rfl)) rfl fun e4 hA4 => by
        refine hAfterMid (.cons (hA4.get 0 rfl) (.cons (hA4.get 14 rfl) (.cons (hA4.get 18 rfl)
          (.cons (by rw [hA4.get 19 rfl, hPeer]; rfl)
          (.cons (by rw [hA4.get 22 rfl]; dsimp only [sessEntry, hdr, initFresh, initSessToFVal, handshakeHdrToFVal]; rw [hOpk, hPeer]; rfl)
          (.cons (by rw [hA4.get 24 rfl]; dsimp only [hdr, handshakeHdrToFVal]; rw [hOpk]; rfl)
          (.cons (hA4.get 25 rfl) .nil))))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first | rfl | exact nat_le_ble rfl
    · refine evalOk_peel (n := 12) (((hA3b.rebind 10 (.tagged 1 (.tuple [.nat op.1.toNat, .bytes op.2])) (by rw [hA3b.get 10 rfl, hOpk]; rfl)).rebind 19 (.bool true)
        (by rw [hA3b.get 19 rfl, hOpk]; rfl)).rebind 4 (.tagged 1 (prinEntryToFVal pe.1 pe.2)) (by rw [hA3b.get 4 rfl, hPeer]; rfl)) rfl fun e4 hA4 => by
        refine hAfterMid (.cons (hA4.get 0 rfl) (.cons (hA4.get 14 rfl) (.cons (hA4.get 18 rfl)
          (.cons (by rw [hA4.get 19 rfl, hPeer]; rfl)
          (.cons (by rw [hA4.get 22 rfl]; dsimp only [sessEntry, hdr, initFresh, initSessToFVal, handshakeHdrToFVal]; rw [hOpk, hPeer]; rfl)
          (.cons (by rw [hA4.get 24 rfl]; dsimp only [hdr, handshakeHdrToFVal]; rw [hOpk]; rfl)
          (.cons (hA4.get 25 rfl) .nil))))))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first | rfl | exact nat_le_ble rfl

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigInitiateFinishEval
