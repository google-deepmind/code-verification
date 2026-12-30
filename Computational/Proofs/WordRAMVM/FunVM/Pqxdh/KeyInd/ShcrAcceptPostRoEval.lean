/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrHandleInitEval -- proof-setup: allow-public-import

/-!
# SH-CR `FunVM` `acceptFinishFn` (fn 60) Post-DH4 & Post-RO Evaluation

Provides:
1. `RespUsedInv`: side invariant linking `respSessions` IDs to `usedRecvOPK` / `usedRecvNoOPK`.
2. `opkOptToFVal`, `mkAcceptBase`, `mkAcceptRespEntry`, and `acceptFinishSpec`.
3. `AccFinPost` and post-DH4 / post-RO `EvalOk` lemmas (`eval_accFinPostDh4`, `eval_mkRespNone_at`,
   `add_prim_step`) supporting `eval_acceptFinishFn` in `ShcrAcceptFinishEval`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval

open OracleComp OracleSpec
open _root_.SignalPqxdh (Setup Bytes DRKey PrincipalEntry SpkBundleEntry OpkEntry HandshakeHdr
  SessionId KeyIndRespEntry KeyIndResponse PrimQuery primSpec buildSecrets)
open _root_.SignalPqxdh.Security.RoKem (KeyIndShCrState RecvKemRecord spkBundleFlatIdx)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FVar FStmt FProg FEnv FCost OracleHandler)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree HasAvlFns)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (HandlesPrimOracle CryptoInstalled
  primAnsToFVal optToFVal drKeyToFVal sampleDRKey96VM idPrimKemDecaps idBuildSecrets
  idSampleDRKey96 seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId idRevList
  idFindHonestPrin idSessionPartner idFindPartner idMapConsumeOpk idEvalRo revListFn
  findHonestPrinFn sessionPartnerFn findPartnerFn mapConsumeOpkFn evalRoFn mkRespNone
  sessionIdToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalPureBlock
  evalPurePrefix PrimCostBounded ShcrVMState ShcrVMInv prinEntryToFVal spkEntryToFVal
  opkEntryToFVal initSessToFVal respSessToFVal shcrVMStateToFVal hdrBytesLe shortAns_kemDecaps_len
  fuel_succ_of_add_le le_maxB_of_le_pow14 le_maxB_of_eq_32
  RegMap rmGet rmSet EnvAgrees evalOk_peel_regs evalOk_block_regs
  evalOk_seq_call_regs evalOk_seq_call_pure_regs evalOk_ifTrue_true_regs evalOk_ifTrue_false_regs
  nv nle_trans)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPureHelpers (eval_mapConsumeOpkFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (fcost_add_steps
  fcost_add_bulk fcost_add_q fcost_add_heap EmitShort primUnitStep primUnitBulk primUnitHeap
  findHonestPrinSpec eval_findHonestPrinFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (ShcrVMStructInv
  PartnerFields hasPartnerFields_init hasPartnerFields_resp findPartnerSpec eval_findPartnerFn
  evalRoSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrInitEval (buildSecrets_length_le
  eval_call_kemDecaps eval_call_buildSecrets eval_call_evalRo eval_call_sampleDRKey96)

/-! ## 1. `RespUsedInv` & `acceptFinishSpec` -/

/-- Encode optional OPK entry in `acceptFinishFn`'s argument tuple (`.unit` when `none`). -/
@[expose] def opkOptToFVal (k j thirdVal : Nat) : Option OpkEntry → FVal
  | some oe => opkEntryToFVal (k, j, thirdVal) oe
  | none => .unit

/-- Side invariant: every responder session's ID is already recorded in `usedRecvOPK` or
    `usedRecvNoOPK`, guaranteeing `Nodup` of `respSessions` IDs when `handleAcceptFn` succeeds. -/
@[expose] def RespUsedInv {S : Setup} (vs : ShcrVMState S) : Prop :=
  ∀ r ∈ vs.hst.base.respSessions, match r.sid with
    | .recvOPK k j o => (k.val, j.val, o.val) ∈ vs.hst.base.usedRecvOPK
    | .recvNoOPK k j l => (k.val, j.val, l.val) ∈ vs.hst.base.usedRecvNoOPK
    | _ => False

/-- Construct the responder state update after RO evaluation in `acceptFinishSpec`. -/
@[expose] def mkAcceptBase {S : Setup} (vs : ShcrVMState S) (isOpk : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (bEntry : SpkBundleEntry)
    (hdr : HandshakeHdr) (ss : Bytes) (roCache' : List (Bytes × DRKey)) : KeyIndShCrState S :=
  let opkEntries' := if isOpk then
    vs.hst.base.opkEntries.map fun e =>
      if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e
    else vs.hst.base.opkEntries
  let usedOpk' := if isOpk then (k.val, j.val, thirdVal) :: vs.hst.base.usedRecvOPK
    else vs.hst.base.usedRecvOPK
  let usedNo' := if isOpk then vs.hst.base.usedRecvNoOPK
    else (k.val, j.val, thirdVal) :: vs.hst.base.usedRecvNoOPK
  let seen' := (k.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: vs.hst.base.seenKyberBaseKeys
  let recEntry : RecvKemRecord := {
    bIdx := spkBundleFlatIdx S k j, k := k.val, j := j.val,
    pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk, kemCt := hdr.kemCt, kemSs := ss }
  { vs.hst with
    base := { vs.hst.base with
      opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNo',
      seenKyberBaseKeys := seen', roCache := roCache' },
    recvKemRecs := recEntry :: vs.hst.recvKemRecs }

/-- Construct the responder session entry (with final `drKeyRand`). -/
@[expose] def mkAcceptRespEntry {S : Setup} (isOpk : Bool) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr) (senderHonest : Bool) (dk drKeyRand : DRKey) : KeyIndRespEntry S :=
  { sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
    opkPk? := if isOpk then oEntry?.map (·.opkPk) else none,
    pqspkPk := bEntry.pqspkPk, hdr := hdr, senderHonest := senderHonest,
    drKeyReal := dk, drKeyRand := drKeyRand, tested := false, revealed := false }

/-- Pure `OracleComp` specification for `acceptFinishFn` (fn 60). -/
@[expose] def acceptFinishSpec {ι : Type} {W : OracleSpec ι} {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) := do
  let canon ← emitPrim (.isCanonical hdr.ekAPk)
  if !canon then pure (.noneResp, vs.hst)
  else do
    let dh1 ← emitPrim (.x25519 bEntry.spkSk hdr.ikAPk)
    if dh1 == List.replicate 32 0 then pure (.noneResp, vs.hst)
    else do
      let dh2 ← emitPrim (.x25519 kEntry.secIKA0 hdr.ekAPk)
      if dh2 == List.replicate 32 0 then pure (.noneResp, vs.hst)
      else do
        let dh3 ← emitPrim (.x25519 bEntry.spkSk hdr.ekAPk)
        if dh3 == List.replicate 32 0 then pure (.noneResp, vs.hst)
        else do
          (if isOpk then do
              let dh4 ← emitPrim (.x25519 ((oEntry?.map (·.opkSk)).getD []) hdr.ekAPk)
              pure (dh4 != List.replicate 32 0, some dh4)
            else pure (true, none)) >>= fun p4 =>
          if !p4.1 then pure (.noneResp, vs.hst)
          else do
            match ← emitPrim (.kemDecaps bEntry.pqspkSk hdr.kemCt) with
            | none => pure (.noneResp, vs.hst)
            | some ss => do
              let secrets := buildSecrets dh1 dh2 dh3 p4.2 ss
              let (dk, roCache') ← evalRoSpec (W := W) vs.hst.base.roCache secrets
              let hst1 := mkAcceptBase vs isOpk k j thirdVal bEntry hdr ss roCache'
              let senderHonest := (← findHonestPrinSpec emitPrim vs.hst.base.principals hdr.ikAPk).isSome
              let rBase := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest dk dk
              let found? ← findPartnerSpec emitPrim PartnerFields.ofInit vs.hst.base.sessions (.ofResp rBase)
              (match found? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
                let rFinal := { rBase with drKeyRand := drKeyRand }
                let hst' := { hst1 with base := { hst1.base with respSessions := rFinal :: hst1.base.respSessions } }
                pure (if senderHonest then .acceptFreshResp else .drKeyResp dk, hst')

/-! ## 2. Post-DH4 & Post-RO Evaluation of `acceptFinishFn` (fn 60) -/

section EvalAcceptFinish
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {oracleSem : OracleHandler W}
  {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {cS cB cH : Nat}

@[expose] def accFinPostRoStmt : FStmt :=
  seqList [
    .ifTrue 1 (seqList [
      .getField 25 0 3, .call 25 idMapConsumeOpk [25, 3, 4, 5], .setField 0 0 3 25,
      .mkTuple 25 [3, 4, 5], .getField 26 0 6, .mkCons 26 25 26, .setField 0 0 6 26,
      .getField 25 8 4, .mkTag 25 1 25,
      .mkTuple 26 [4, 5], .mkTuple 26 [3, 26], .mkTag 26 2 26])
      (seqList [
        .mkTuple 25 [3, 4, 5], .getField 26 0 7, .mkCons 26 25 26, .setField 0 0 7 26,
        .constUnit 25, .mkTag 25 0 25,
        .mkTuple 26 [4, 5], .mkTuple 26 [3, 26], .mkTag 26 3 26]),
    .mkTuple 27 [3, 13, 12, 11], .getField 28 0 8, .mkCons 28 27 28, .setField 0 0 8 28,
    .setField 0 0 9 24,
    .getField 27 0 13, .mkCons 27 14 27, .setField 0 0 13 27,
    .getField 27 0 1, .call 27 idFindHonestPrin [27, 10],
    .getTag 27 27, .constNat 28 1, .natOp 27 .eq 27 28,
    .getField 18 6 2, .getField 19 7 3, .getField 20 7 5, .constBool 28 false,
    .mkTuple 24 [26, 18, 19, 25, 20, 10, 11, 14, 27, 23, 23, 28, 28],
    .getField 25 0 4, .call 25 idFindPartner [25, 24],
    .getTag 26 25, .constNat 28 1, .natOp 26 .eq 26 28,
    .ifTrue 26 (seqList [.getPay 25 25, .getField 25 25 10]) (.call 25 (cryptoBaseId + idSampleDRKey96) []),
    .setField 24 24 10 25, .getField 25 0 5, .mkCons 25 24 25, .setField 0 0 5 25,
    .ifTrue 27 (seqList [.constUnit 26, .mkTag 26 7 26]) (.mkTag 26 8 23),
    .mkTuple 0 [0, 26]]

@[expose] def accFinPostRoComp {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) (ss : Bytes)
    (dk : DRKey) (roCache' : List (Bytes × DRKey)) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) := do
  let hst1 := mkAcceptBase vs isOpk k j thirdVal bEntry hdr ss roCache'
  let senderHonest := (← findHonestPrinSpec emitPrim vs.hst.base.principals hdr.ikAPk).isSome
  let rBase := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest dk dk
  let found? ← findPartnerSpec emitPrim PartnerFields.ofInit vs.hst.base.sessions (.ofResp rBase)
  (match found? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
    let rFinal := { rBase with drKeyRand := drKeyRand }
    let hst' := { hst1 with base := { hst1.base with respSessions := rFinal :: hst1.base.respSessions } }
    pure (if senderHonest then .acceptFreshResp else .drKeyResp dk, hst')

@[expose] def accFinPostDh4Stmt : FStmt :=
  seqList [
    .getField 22 7 4, .call 22 (cryptoBaseId + idPrimKemDecaps) [22, 14],
    .getTag 23 22, .constNat 24 1, .natOp 15 .eq 23 24,
    .ifTrue 15 (seqList [
      .getPay 22 22, .call 23 (cryptoBaseId + idBuildSecrets) [18, 19, 20, 21, 22],
      .getField 24 0 9, .call 24 idEvalRo [24, 23], .getField 23 24 0, .getField 24 24 1,
      accFinPostRoStmt]) (mkRespNone 0 0 25 26)]

@[expose] def accFinPostDh4Comp {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (vs : ShcrVMState S) (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat)
    (sid : SessionId S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr) (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) :
    OracleComp (unifSpec + W) (KeyIndResponse × KeyIndShCrState S) := do
  match ← emitPrim (.kemDecaps bEntry.pqspkSk hdr.kemCt) with
  | none => pure (.noneResp, vs.hst)
  | some ss => do
    let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
    let (dk, roCache') ← evalRoSpec (W := W) vs.hst.base.roCache secrets
    accFinPostRoComp emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dk roCache'

@[expose] def AccFinPost {S : Setup}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (cS cB cH mOn mOff roK qK qC sM sC bM bC bX hM hB hC : Nat)
    (vs : ShcrVMState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (res : KeyIndResponse × KeyIndShCrState S) (e' : FEnv) (c : FCost) : Prop :=
  ∃ t' : AvlTree,
    let vs' : ShcrVMState S := { vs with hst := res.2, roTree := t' }
    e' 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal res.1] ∧
    ShcrVMStructInv S (mOn + 1) mOff vs' ∧
    (RespUsedInv vs → RespUsedInv vs') ∧
    c.q ≤ qK * mOn + qC ∧
    (∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
      hdrBytesLe maxB hdr →
      kEntry.secIKA0.length ≤ maxB → kEntry.ikAPk.length ≤ maxB →
      bEntry.spkSk.length ≤ maxB → bEntry.spkPk.length ≤ maxB →
      bEntry.pqspkSk.length ≤ maxB → bEntry.pqspkPk.length ≤ maxB →
      (∀ oe, oEntry? = some oe → oe.opkSk.length ≤ maxB ∧ oe.opkPk.length ≤ maxB) →
      ShcrVMInv S (mOn + 1) mOff maxB vs' ∧
      c.steps ≤ (qK * mOn + qC) * primUnitStep cS maxB + roK * (200 * (vs.roTree.height + 1)) + sM * mOn + sC ∧
      c.bulk ≤ (qK * mOn + qC) * primUnitBulk cB maxB + (roK * (4 * (vs.roTree.height + 1)) + bM * mOn + bC) * maxB + bX ∧
      c.heap ≤ (qK * mOn + qC) * primUnitHeap cH maxB + roK * (140 * (vs.roTree.height + 1)) + hM * mOn + hB * maxB + hC)

private theorem mkReg {env : FEnv} {m m' : RegMap} (hA : EnvAgrees env m) (r : FVar) {v : FVal}
    (hr : rmGet m r = some v) (hA' : EnvAgrees env m') : EnvAgrees env ((r, v) :: m') :=
  EnvAgrees.cons (hA.get r hr) hA'

private theorem buildSecrets_len_le_maxB {dh1 dh2 dh3 ss : Bytes} {dh4? : Option Bytes} {maxB : Nat}
    (h1 : dh1.length ≤ 2 ^ 14) (h2 : dh2.length ≤ 2 ^ 14) (h3 : dh3.length ≤ 2 ^ 14)
    (h4 : ∀ d4, dh4? = some d4 → d4.length ≤ 2 ^ 14) (hss : ss.length ≤ 2 ^ 14)
    (hM : 2 ^ 17 ≤ maxB) : (buildSecrets dh1 dh2 dh3 dh4? ss).length ≤ maxB := by
  have hd4 : (match dh4? with | none => 0 | some d4 => d4.length) ≤ 2 ^ 14 := by
    cases dh4? with
    | none => exact Nat.zero_le _
    | some d4 => exact h4 d4 rfl
  exact Nat.le_trans (buildSecrets_length_le dh1 dh2 dh3 dh4? ss)
    (Nat.le_trans (nle_trans [] (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.le_refl 32) h1) h2) h3) hd4) hss)
      (e1 := 32 + 16384 + 16384 + 16384 + 16384 + 16384) (e2 := 131072)) hM)

private theorem evalOk_peel_isSome {p : FProg} {fuel : Nat} {dst src tmp : FVar}
    (hdt : dst ≠ tmp) {α : Type} (f : α → FVal) (x : Option α)
    {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) (hr : rmGet m src = some (optToFVal f x))
    {sRest : FStmt} {β : Type} {comp : OracleComp (unifSpec + W) β}
    {post : β → FEnv → FCost → Prop}
    (hRest : ∀ e' cPre, EnvAgrees e' (rmSet (rmSet m tmp (.nat 1)) dst (.bool x.isSome)) →
      cPre.q = 0 → cPre.steps ≤ 6 → cPre.bulk = 0 → cPre.heap ≤ 8 →
      EvalOk oracleSem p fuel sRest e' comp (fun a e c => post a e (cPre + c))) :
    EvalOk oracleSem p fuel
      (.seq (.getTag dst src) (.seq (.constNat tmp 1) (.seq (.natOp dst .eq dst tmp) sRest)))
      env comp post := by
  have hsrc := hA.get src hr
  have htd : tmp ≠ dst := hdt.symm
  have hUpd : ∀ (t : Nat) (b : Bool),
      Function.update (Function.update (Function.update env dst (.nat t)) tmp (.nat 1)) dst (.bool b) =
      Function.update (Function.update env tmp (.nat 1)) dst (.bool b) := by
    intro t b; funext v
    by_cases h1 : v = dst
    · subst h1; simp [Function.update]
    · by_cases h2 : v = tmp
      · subst h2; simp [Function.update, h1]
      · simp [Function.update, h1, h2]
  cases x with
  | none =>
    refine EvalOk.peel_prefix (n := 3) (sRest := sRest)
      (env' := Function.update (Function.update env tmp (.nat 1)) dst (.bool false))
      (cPre := { steps := 3, heap := 6 }) ?_ ?_
    · simp only [evalPurePrefix, evalPureBlock, FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval,
        optToFVal, hsrc, Function.update, hdt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, hUpd 0 false, rfl⟩
    · exact hRest _ _ ((hA.update tmp (.nat 1)).update dst (.bool false))
        rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
  | some a =>
    refine EvalOk.peel_prefix (n := 3) (sRest := sRest)
      (env' := Function.update (Function.update env tmp (.nat 1)) dst (.bool true))
      (cPre := { steps := 3, heap := 6 }) ?_ ?_
    · simp only [evalPurePrefix, evalPureBlock, FunVM.Syntax.evalPureAtom, FunVM.Syntax.FBinOp.eval,
        optToFVal, hsrc, Function.update, hdt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      exact ⟨trivial, hUpd 1 true, rfl⟩
    · exact hRest _ _ ((hA.update tmp (.nat 1)).update dst (.bool true))
        rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)

theorem AccFinPost.mono {S : Setup}
    {mOn mOff roK1 qK1 qC1 sM1 sC1 bM1 bC1 bX1 hM1 hB1 hC1 roK2 qK2 qC2 sM2 sC2 bM2 bC2 bX2 hM2 hB2 hC2 : Nat}
    {vs : ShcrVMState S} {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {oEntry? : Option OpkEntry} {hdr : HandshakeHdr}
    {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c : FCost}
    (h : AccFinPost emitPrim cS cB cH mOn mOff roK1 qK1 qC1 sM1 sC1 bM1 bC1 bX1 hM1 hB1 hC1 vs kEntry bEntry oEntry? hdr res e' c)
    (hRo : roK1 ≤ roK2) (hqK : qK1 ≤ qK2) (hqC : qC1 ≤ qC2) (hsM : sM1 ≤ sM2) (hsC : sC1 ≤ sC2)
    (hbM : bM1 ≤ bM2) (hbC : bC1 ≤ bC2) (hbX : bX1 ≤ bX2) (hhM : hM1 ≤ hM2) (hhB : hB1 ≤ hB2) (hhC : hC1 ≤ hC2) :
    AccFinPost emitPrim cS cB cH mOn mOff roK2 qK2 qC2 sM2 sC2 bM2 bC2 bX2 hM2 hB2 hC2 vs kEntry bEntry oEntry? hdr res e' c := by
  rcases h with ⟨t', h0, hSt, hRU, hq, hc⟩
  have hQ : qK1 * mOn + qC1 ≤ qK2 * mOn + qC2 := Nat.add_le_add (Nat.mul_le_mul_right mOn hqK) hqC
  refine ⟨t', h0, hSt, hRU, Nat.le_trans hq hQ, fun {maxB} hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
  obtain ⟨hInv', hs, hb, hh⟩ := hc hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
  exact ⟨hInv',
    Nat.le_trans hs (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ hQ) (Nat.mul_le_mul_right _ hRo)) (Nat.mul_le_mul_right _ hsM)) hsC),
    Nat.le_trans hb (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hQ)
      (Nat.mul_le_mul_right maxB (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_right _ hRo) (Nat.mul_le_mul_right _ hbM)) hbC))) hbX),
    Nat.le_trans hh (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ hQ) (Nat.mul_le_mul_right _ hRo))
      (Nat.mul_le_mul_right _ hhM)) (Nat.mul_le_mul_right _ hhB)) hhC)⟩

theorem AccFinPost.add_const {S : Setup}
    {mOn mOff roK qK qC sM sC bM bC bX hM hB hC dSC dBX dHC : Nat}
    {vs : ShcrVMState S} {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {oEntry? : Option OpkEntry} {hdr : HandshakeHdr}
    {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c0 c : FCost}
    (hq0 : c0.q = 0) (hs0 : c0.steps ≤ dSC) (hb0 : c0.bulk ≤ dBX) (hh0 : c0.heap ≤ dHC)
    (h : AccFinPost emitPrim cS cB cH mOn mOff roK qK qC sM sC bM bC bX hM hB hC vs kEntry bEntry oEntry? hdr res e' c) :
    AccFinPost emitPrim cS cB cH mOn mOff roK qK qC sM (sC + dSC) bM bC (bX + dBX)
      hM hB (hC + dHC) vs kEntry bEntry oEntry? hdr res e' (c0 + c) := by
  rcases h with ⟨t', h0, hSt, hRU, hq, hc⟩
  refine ⟨t', h0, hSt, hRU, by rw [fcost_add_q, hq0, Nat.zero_add]; exact hq,
    fun hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
  obtain ⟨hInv', hs, hb, hh⟩ := hc hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
  exact ⟨hInv',
    by rw [fcost_add_steps]; exact nle_trans [_, sC, dSC] (Nat.add_le_add hs0 hs) (e1 := nv 2 + (nv 0 + nv 1)) (e2 := nv 0 + (nv 1 + nv 2)),
    by rw [fcost_add_bulk]; exact nle_trans [_, bX, dBX] (Nat.add_le_add hb0 hb) (e1 := nv 2 + (nv 0 + nv 1)) (e2 := nv 0 + (nv 1 + nv 2)),
    by rw [fcost_add_heap]; exact nle_trans [_, hC, dHC] (Nat.add_le_add hh0 hh) (e1 := nv 2 + (nv 0 + nv 1)) (e2 := nv 0 + (nv 1 + nv 2))⟩

theorem AccFinPost.add_one {S : Setup}
    {mOn mOff roK qK qC sM sC bM bC bX hM hB hC : Nat}
    {vs : ShcrVMState S} {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {oEntry? : Option OpkEntry} {hdr : HandshakeHdr}
    {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c : FCost}
    (h : AccFinPost emitPrim cS cB cH mOn mOff roK qK qC sM sC bM bC bX hM hB hC vs kEntry bEntry oEntry? hdr res e' c) :
    AccFinPost emitPrim cS cB cH mOn mOff roK qK qC sM (sC + 1) bM bC bX hM hB hC
      vs kEntry bEntry oEntry? hdr res e' ({ steps := 1 } + c) :=
  h.add_const (dSC := 1) (dBX := 0) (dHC := 0) rfl (Nat.le_refl 1) (Nat.le_refl 0) (Nat.le_refl 0)

theorem eval_mkRespNone_at {S : Setup} {p : FProg} {fuel mOn mOff : Nat}
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (env : FEnv) (h0 : env 0 = shcrVMStateToFVal vs) :
    EvalOk oracleSem p fuel (mkRespNone 0 0 25 26) env (pure (.noneResp, vs.hst))
      (AccFinPost emitPrim cS cB cH mOn mOff 0 0 0 0 10 0 0 0 0 0 15 vs kEntry bEntry oEntry? hdr) := by
  refine evalOk_block_regs (EnvAgrees.cons h0 .nil) rfl rfl ?_; intro _ hA
  exact ⟨vs.roTree, hA.get 0 rfl, hSt.mono (Nat.le_succ _) (Nat.le_refl _), id, Nat.zero_le _,
    fun _ hInv _ _ _ _ _ _ _ _ => ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
      Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl), Nat.zero_le _,
      Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl)⟩⟩

private theorem eval_accFinPostPartner {S : Setup} {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    {mOn mOff fuel : Nat} (vs : ShcrVMState S) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (hFuel : 2 ≤ fuel) (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, ∃ oe, thirdVal = o.val ∧ sid = .recvOPK k j o ∧
                  oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.hst.base.usedRecvOPK) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧
                  oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.hst.base.usedRecvNoOPK))
    (hRespFresh : ∀ r ∈ vs.hst.base.respSessions, r.sid ≠ sid)
    (ss : Bytes) (dk : DRKey) (roCache' : List (Bytes × DRKey))
    (t' : AvlTree) (hwf' : t'.wf) (hsz' : t'.size ≤ vs.roTree.size + 1)
    (hsy' : ∀ q, t'.lookup q = (roCache'.find? fun p => p.1 == q).map fun p => drKeyToFVal p.2)
    (hdr' : t'.AllKV fun _ v => ∃ d, v = drKeyToFVal d ∧ d.rootKey.length = 32 ∧ d.chainKey.length = 32 ∧ d.pqrKey.length = 32)
    (hDk1 : dk.rootKey.length = 32) (hDk2 : dk.chainKey.length = 32) (hDk3 : dk.pqrKey.length = 32)
    (hAllKV : EmitShort emitPrim → ∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
      t'.AllKV fun q v => q.length ≤ maxB ∧ ∃ d, v = drKeyToFVal d ∧ d.rootKey.length = 32 ∧ d.chainKey.length = 32 ∧ d.pqrKey.length = 32)
    (senderHonest : Bool) (found? : Option (SignalPqxdh.KeyIndInitiatorEntry S))
    (hFoundMem : ∀ s, found? = some s → s ∈ vs.hst.base.sessions)
    (env : FEnv)
    (hA : EnvAgrees env [
      (0, shcrVMStateToFVal { vs with hst := mkAcceptBase vs isOpk k j thirdVal bEntry hdr ss roCache', roTree := t' }),
      (23, drKeyToFVal dk),
      (24, respSessToFVal (mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest dk dk)),
      (25, optToFVal initSessToFVal found?),
      (27, .bool senderHonest)]) :
    EvalOk oracleSem p fuel (seqList [
      .getTag 26 25, .constNat 28 1, .natOp 26 .eq 26 28,
      .ifTrue 26 (seqList [.getPay 25 25, .getField 25 25 10]) (.call 25 (cryptoBaseId + idSampleDRKey96) []),
      .setField 24 24 10 25, .getField 25 0 5, .mkCons 25 24 25, .setField 0 0 5 25,
      .ifTrue 27 (seqList [.constUnit 26, .mkTag 26 7 26]) (.mkTag 26 8 23),
      .mkTuple 0 [0, 26]]) env
      ((match found? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W)) >>= fun drKeyRand =>
        let rFinal := { mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest dk dk with drKeyRand := drKeyRand }
        let hst1 := mkAcceptBase vs isOpk k j thirdVal bEntry hdr ss roCache'
        pure (if senderHonest then .acceptFreshResp else .drKeyResp dk,
          { hst1 with base := { hst1.base with respSessions := rFinal :: hst1.base.respSessions } }))
      (AccFinPost emitPrim cS cB cH mOn mOff 0 0 0 0 180 0 0 100 0 0 260 vs kEntry bEntry oEntry? hdr) := by
  let hst1 := mkAcceptBase vs isOpk k j thirdVal bEntry hdr ss roCache'
  let rBase := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest dk dk
  dsimp only [seqList]
  refine evalOk_peel_isSome (by decide) initSessToFVal found? hA rfl fun e1 c1 hA1 hq1 hs1 hb1 hh1 => ?_
  have hRand : EvalOk oracleSem p fuel
      (.ifTrue 26 (seqList [.getPay 25 25, .getField 25 25 10]) (.call 25 (cryptoBaseId + idSampleDRKey96) [])) e1
      (match found? with | some s => pure s.drKeyRand | none => sampleDRKey96VM (W := W))
      (fun drK e2 c2 =>
        EnvAgrees e2 [(0, shcrVMStateToFVal { vs with hst := hst1, roTree := t' }),
          (23, drKeyToFVal dk), (24, respSessToFVal rBase), (25, drKeyToFVal drK), (27, .bool senderHonest)] ∧
        (∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
          drK.rootKey.length ≤ maxB ∧ drK.chainKey.length ≤ maxB ∧ drK.pqrKey.length ≤ maxB) ∧
        c2.q = 0 ∧ c2.steps ≤ 115 ∧ c2.bulk = 0 ∧ c2.heap ≤ 120) := by
    cases hF : found? with
    | some s =>
      have hA1' := (hA1.rebind 26 (.bool true) (by rw [hA1.get 26 rfl, hF]; rfl)).rebind
        25 (optToFVal initSessToFVal (some s)) (by rw [hA1.get 25 rfl, hF])
      refine evalOk_ifTrue_true_regs hA1' rfl rfl ?_
      refine evalOk_block_regs hA1' rfl rfl ?_; intro _ hA2
      have hMem := hFoundMem s hF
      exact ⟨mkReg hA2 0 rfl <| mkReg hA2 23 rfl <| mkReg hA2 24 rfl <| mkReg hA2 25 rfl <| mkReg hA2 27 rfl <| .nil,
        fun hInv => ⟨(hInv.sessBytes s hMem).2.2.2.2.2.2.2.2.2.2.1,
          (hInv.sessBytes s hMem).2.2.2.2.2.2.2.2.2.2.2.1, (hInv.sessBytes s hMem).2.2.2.2.2.2.2.2.2.2.2.2⟩,
        rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
    | none =>
      have hA1' := hA1.rebind 26 (.bool false) (by rw [hA1.get 26 rfl, hF]; rfl)
      refine evalOk_ifTrue_false_regs hA1' rfl rfl ?_
      refine (eval_call_sampleDRKey96 hInst (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hFuel) 25 e1).conseq rfl ?_
      intro drK e2 c2 h; rcases h with ⟨he2, h1, h2, h3, hq2, hs2, hb2, hh2⟩; subst he2
      have hA2 := hA1'.update 25 (drKeyToFVal drK)
      exact ⟨mkReg hA2 0 rfl <| mkReg hA2 23 rfl <| mkReg hA2 24 rfl <| mkReg hA2 25 rfl <| mkReg hA2 27 rfl <| .nil,
        fun hInv => ⟨le_maxB_of_eq_32 hInv.maxBGe h1, le_maxB_of_eq_32 hInv.maxBGe h2, le_maxB_of_eq_32 hInv.maxBGe h3⟩,
        by rw [fcost_add_q, Nat.zero_add]; exact hq2,
        by rw [fcost_add_steps]; exact nle_trans [] (Nat.add_le_add_left hs2 1) (e1 := 1 + 110) (e2 := 115),
        by rw [fcost_add_bulk, Nat.zero_add]; exact hb2,
        by rw [fcost_add_heap, Nat.zero_add]; exact Nat.le_trans hh2 (Nat.le_of_ble_eq_true rfl)⟩
  refine ShcrEvalBase.EvalOk.seq_step hRand fun drK e2 c2 h => ?_
  rcases h with ⟨hA2, hDrLen, hq2, hs2, hb2, hh2⟩
  let rFinal : KeyIndRespEntry S := { rBase with drKeyRand := drK }
  let hst' : KeyIndShCrState S := { hst1 with base := { hst1.base with respSessions := rFinal :: hst1.base.respSessions } }
  let vs' : ShcrVMState S := { vs with hst := hst', roTree := t' }
  refine evalOk_peel_regs (n := 4) (cPre := { steps := 4, bulk := 28, heap := 35 }) hA2 rfl ?_; intro _ hA3
  have hA3' : EnvAgrees _ [(0, shcrVMStateToFVal vs'), (23, drKeyToFVal dk), (27, .bool senderHonest)] :=
    EnvAgrees.cons (hA3.get 0 rfl) <| EnvAgrees.cons (hA3.get 23 rfl) <| EnvAgrees.cons (hA3.get 27 rfl) .nil
  clear hA3
  have hTail : ∀ (e4 : FEnv) (c3 c4 : FCost),
      e4 0 = .tuple [shcrVMStateToFVal vs', keyIndRespToFVal (if senderHonest then .acceptFreshResp else .drKeyResp dk)] →
      c3.q = 0 → c3.steps ≤ 25 → c3.bulk ≤ 45 → c3.heap ≤ 115 →
      c4.q = 0 → c4.steps ≤ 10 → c4.bulk = 0 → c4.heap ≤ 10 →
      AccFinPost emitPrim cS cB cH mOn mOff 0 0 0 0 180 0 0 100 0 0 260 vs kEntry bEntry oEntry? hdr
        (if senderHonest then .acceptFreshResp else .drKeyResp dk, hst') e4 (c1 + (c2 + (c3 + c4))) := by
    intro e4 c3 c4 h40 hq3 hs3 hb3 hh3 hq4 hs4 hb4 hh4
    have hOpkMapFst : (vs.hst.base.opkEntries.map fun e =>
        if e.1 == (k.val, j.val, thirdVal) then (e.1, { e.2 with consumed := true }) else e).map Prod.fst =
        vs.hst.base.opkEntries.map Prod.fst := by
      induction vs.hst.base.opkEntries with
      | nil => rfl
      | cons e es ih =>
        simp only [List.map_cons, ih]
        by_cases h : (e.1 == (k.val, j.val, thirdVal)) = true <;> simp [h]
    have hOpkKeys' : (hst'.base.opkEntries.map Prod.fst).Nodup ∧
        ∀ p ∈ hst'.base.opkEntries, p.1.1 < S.N_id ∧ p.1.2.1 < S.N_recv ∧ p.1.2.2 < S.N_opk := by
      dsimp only [hst', hst1, mkAcceptBase]
      cases isOpk with
      | false => simpa only [Bool.false_eq_true, ite_false] using hSt.opkKeys
      | true =>
        simp only [ite_true]
        refine ⟨by rw [hOpkMapFst]; exact hSt.opkKeys.1, fun p hp => ?_⟩
        rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
        by_cases h : (e.1 == (k.val, j.val, thirdVal)) = true <;> simp only [h, ite_true, Bool.false_eq_true, ite_false]
        all_goals exact hSt.opkKeys.2 e he
    have hUsedOpk' : ∀ t ∈ hst'.base.usedRecvOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk := by
      dsimp only [hst', hst1, mkAcceptBase]; intro t ht
      cases isOpk with
      | false => simp only [Bool.false_eq_true, ite_false] at ht; exact hSt.usedOpkKeys t ht
      | true =>
        simp only [ite_true] at ht; rcases hSidInfo.1 rfl with ⟨o, _, rfl, _, _, _⟩
        rcases List.mem_cons.mp ht with rfl | ht; exact ⟨k.isLt, j.isLt, o.isLt⟩; exact hSt.usedOpkKeys t ht
    have hUsedNo' : ∀ t ∈ hst'.base.usedRecvNoOPK, t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk := by
      dsimp only [hst', hst1, mkAcceptBase]; intro t ht
      cases isOpk with
      | true => simp only [ite_true] at ht; exact hSt.usedNoKeys t ht
      | false =>
        simp only [Bool.false_eq_true, ite_false] at ht; rcases hSidInfo.2 rfl with ⟨l, rfl, _, _, _⟩
        rcases List.mem_cons.mp ht with rfl | ht; exact ⟨k.isLt, j.isLt, l.isLt⟩; exact hSt.usedNoKeys t ht
    have hSt' : ShcrVMStructInv S (mOn + 1) mOff vs' :=
      ⟨hwf', hsy', Nat.le_trans hsz' (Nat.succ_le_succ hSt.roSize), hdr', hSt.oneKey, hSt.prinKeys, hSt.spkKeys, hOpkKeys',
       hSt.sessKeys,
       ⟨List.nodup_cons.mpr ⟨fun hMem => by
          rcases List.mem_map.mp hMem with ⟨r, hr, hEq⟩; exact hRespFresh r hr (by simpa [rFinal, rBase, mkAcceptRespEntry] using hEq),
          hSt.respKeys.1⟩,
        fun r hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · dsimp only [rFinal, rBase, mkAcceptRespEntry]
            cases isOpk with
            | true => rcases hSidInfo.1 rfl with ⟨o, _, _, rfl, _, _⟩; trivial
            | false => rcases hSidInfo.2 rfl with ⟨l, _, rfl, _, _⟩; trivial
          · exact hSt.respKeys.2 r hr⟩,
       Nat.le_succ_of_le hSt.prinLen, Nat.le_succ_of_le hSt.spkLen,
       by dsimp only [vs', hst', hst1, mkAcceptBase]; cases isOpk <;> simp [Nat.le_succ_of_le hSt.opkLen],
       Nat.le_succ_of_le hSt.sessLen, Nat.succ_le_succ hSt.respLen,
       by dsimp only [vs', hst', hst1, mkAcceptBase]; cases isOpk; exact Nat.le_succ_of_le hSt.usedOpkLen; exact Nat.succ_le_succ hSt.usedOpkLen,
       by dsimp only [vs', hst', hst1, mkAcceptBase]; cases isOpk; exact Nat.succ_le_succ hSt.usedNoLen; exact Nat.le_succ_of_le hSt.usedNoLen,
       Nat.succ_le_succ hSt.seenLen, Nat.le_succ_of_le hSt.advLen, Nat.succ_le_succ hSt.recvLen,
       Nat.le_succ_of_le hSt.sendLe, hUsedOpk', hUsedNo',
       fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact k.isLt; exact hSt.seenKeys t ht,
       hSt.pausedStruct⟩
    have hRU' : RespUsedInv vs → RespUsedInv vs' := fun hRU r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · cases isOpk with
        | true => rcases hSidInfo.1 rfl with ⟨o, _, rfl, hS, _, _⟩; simp [vs', hst', hst1, mkAcceptBase, rFinal, rBase, mkAcceptRespEntry, hS]
        | false => rcases hSidInfo.2 rfl with ⟨l, rfl, hS, _, _⟩; simp [vs', hst', hst1, mkAcceptBase, rFinal, rBase, mkAcceptRespEntry, hS]
      · have hOld := hRU r hr; dsimp only [vs', hst', hst1, mkAcceptBase]
        cases hRS : r.sid with
        | recvOPK k' j' o' => simp only [hRS] at hOld; cases isOpk <;> simp [hOld]
        | recvNoOPK k' j' l' => simp only [hRS] at hOld; cases isOpk <;> simp [hOld]
        | sendOPK _ _ => simp only [hRS] at hOld
        | sendNoOPK _ _ => simp only [hRS] at hOld
    refine ⟨t', h40, hSt', hRU',
      by simp only [fcost_add_q, hq1, hq2, hq3, hq4, Nat.zero_add]; exact Nat.zero_le _,
      fun {maxB} hSh hInv hHdr _ hk2 _ hbp2 _ hbp4 ho => ?_⟩
    have hDrB := hDrLen hInv; have hMaxB := hInv.maxBGe
    have hOpkBy' : ∀ p ∈ hst'.base.opkEntries, p.2.opkSk.length ≤ maxB ∧ p.2.opkPk.length ≤ maxB := by
      dsimp only [hst', hst1, mkAcceptBase]; intro p hp
      cases isOpk with
      | false => simp only [Bool.false_eq_true, ite_false] at hp; exact hInv.opkBytes p hp
      | true =>
        simp only [ite_true] at hp; rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
        by_cases h : (e.1 == (k.val, j.val, thirdVal)) = true <;> simp only [h, ite_true, Bool.false_eq_true, ite_false]
        all_goals exact hInv.opkBytes e he
    have hRespBy' : ∀ r ∈ hst'.base.respSessions,
        r.respIkPk.length ≤ maxB ∧ r.spkPk.length ≤ maxB ∧
        (∀ pk, r.opkPk? = some pk → pk.length ≤ maxB) ∧ r.pqspkPk.length ≤ maxB ∧
        r.hdr.ikAPk.length ≤ maxB ∧ r.hdr.ekAPk.length ≤ maxB ∧ r.hdr.kemCt.length ≤ maxB ∧
        r.drKeyReal.rootKey.length ≤ maxB ∧ r.drKeyReal.chainKey.length ≤ maxB ∧ r.drKeyReal.pqrKey.length ≤ maxB ∧
        r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨by simpa [rFinal, rBase, mkAcceptRespEntry] using hk2,
          by simpa [rFinal, rBase, mkAcceptRespEntry] using hbp2, fun pk hpk => ?_,
          by simpa [rFinal, rBase, mkAcceptRespEntry] using hbp4,
          by simpa [rFinal, rBase, mkAcceptRespEntry] using hHdr.1,
          by simpa [rFinal, rBase, mkAcceptRespEntry] using hHdr.2.1,
          by simpa [rFinal, rBase, mkAcceptRespEntry] using hHdr.2.2,
          le_maxB_of_eq_32 hMaxB hDk1, le_maxB_of_eq_32 hMaxB hDk2, le_maxB_of_eq_32 hMaxB hDk3,
          hDrB.1, hDrB.2.1, hDrB.2.2⟩
        dsimp only [rFinal, rBase, mkAcceptRespEntry] at hpk
        cases isOpk with
        | false => simp at hpk
        | true =>
          cases hO : oEntry? with
          | none => simp [hO] at hpk
          | some oe => simp [hO] at hpk; subst hpk; exact (ho oe hO).2
      · exact hInv.respBytes r hr
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, hb1, hb2, hb4, Nat.zero_add, Nat.add_zero]
    exact ⟨⟨hInv.maxBGe, hSt'.roWf, hSt'.roSync, hSt'.roSize, hAllKV hSh hInv, hSt'.oneKey,
      hSt'.prinKeys, hSt'.spkKeys, hSt'.opkKeys, hSt'.sessKeys, hSt'.respKeys,
      hSt'.prinLen, hSt'.spkLen, hSt'.opkLen, hSt'.sessLen, hSt'.respLen,
      hSt'.usedOpkLen, hSt'.usedNoLen, hSt'.seenLen, hSt'.advLen, hSt'.recvLen, hSt'.sendLe,
      hInv.prinBytes, hInv.spkBytes, hOpkBy', hInv.sessBytes, hRespBy',
      hSt'.usedOpkKeys, hSt'.usedNoKeys, hSt'.seenKeys,
      fun t ht => by rcases List.mem_cons.mp ht with rfl | ht; exact hHdr.2.1; exact hInv.seenBytes t ht,
      hInv.advBytes,
      fun r hr => by rcases List.mem_cons.mp hr with rfl | hr; exact hHdr.2.2; exact hInv.recvBytes r hr,
      hInv.metaBytes, hInv.pausedOk⟩,
      Nat.le_add_left_of_le (nle_trans [] (Nat.add_le_add hs1 (Nat.add_le_add hs2
        (Nat.add_le_add hs3 hs4))) (e1 := 6 + (115 + (25 + 10))) (e2 := 180)),
      Nat.le_add_left_of_le (Nat.le_trans hb3 (Nat.le_of_ble_eq_true rfl)),
      Nat.le_add_left_of_le (nle_trans [] (Nat.add_le_add hh1 (Nat.add_le_add hh2
        (Nat.add_le_add hh3 hh4))) (e1 := 8 + (120 + (115 + 10))) (e2 := 260))⟩
  cases senderHonest with
  | true =>
    refine evalOk_block_regs hA3' rfl rfl ?_; intro e4 hA4
    exact hTail e4 _ _ (hA4.get 0 rfl) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)
  | false =>
    refine evalOk_block_regs hA3' rfl rfl ?_; intro e4 hA4
    exact hTail e4 _ _ (hA4.get 0 rfl) rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl) rfl (Nat.le_of_ble_eq_true rfl)

private theorem eval_accFinPostRo (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg} (hInst : CryptoInstalled cryptoBaseId p)
    (hRev : p[idRevList]? = some revListFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn) (hFPa : p[idFindPartner]? = some findPartnerFn)
    (hMC : p[idMapConsumeOpk]? = some mapConsumeOpkFn)
    {S : Setup} {mOn mOff fuel : Nat} (vs : ShcrVMState S) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (hdr : HandshakeHdr)
    (hFuel : mOn + 5 ≤ fuel) (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, ∃ oe, thirdVal = o.val ∧ sid = .recvOPK k j o ∧
                  oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.hst.base.usedRecvOPK) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧
                  oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.hst.base.usedRecvNoOPK))
    (hRespFresh : ∀ r ∈ vs.hst.base.respSessions, r.sid ≠ sid)
    (ss : Bytes) (dk : DRKey) (roCache' : List (Bytes × DRKey))
    (t' : AvlTree) (hwf' : t'.wf) (hsz' : t'.size ≤ vs.roTree.size + 1)
    (hsy' : ∀ q, t'.lookup q = (roCache'.find? fun p => p.1 == q).map fun p => drKeyToFVal p.2)
    (hdr' : t'.AllKV fun _ v => ∃ d, v = drKeyToFVal d ∧ d.rootKey.length = 32 ∧ d.chainKey.length = 32 ∧ d.pqrKey.length = 32)
    (hDk1 : dk.rootKey.length = 32) (hDk2 : dk.chainKey.length = 32) (hDk3 : dk.pqrKey.length = 32)
    (hAllKV : EmitShort emitPrim → ∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
      t'.AllKV fun q v => q.length ≤ maxB ∧ ∃ d, v = drKeyToFVal d ∧ d.rootKey.length = 32 ∧ d.chainKey.length = 32 ∧ d.pqrKey.length = 32)
    (env : FEnv)
    (hA : EnvAgrees env [
      (0, shcrVMStateToFVal vs), (1, .bool isOpk),
      (3, .nat k.val), (4, .nat j.val), (5, .nat thirdVal),
      (6, prinEntryToFVal k.val kEntry), (7, spkEntryToFVal (k.val, j.val) bEntry),
      (8, opkOptToFVal k.val j.val thirdVal oEntry?),
      (10, .bytes hdr.ikAPk), (11, .bytes hdr.ekAPk),
      (12, .nat hdr.spkId.toNat), (13, .nat hdr.pqspkId.toNat), (14, .bytes hdr.kemCt),
      (23, drKeyToFVal dk), (24, t'.toFVal)]) :
    EvalOk oracleSem p fuel accFinPostRoStmt env
      (accFinPostRoComp emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dk roCache')
      (AccFinPost emitPrim cS cB cH mOn mOff 0 10 0 185 350 9 0 300 190 0 680 vs kEntry bEntry oEntry? hdr) := by
  let hst1 := mkAcceptBase vs isOpk k j thirdVal bEntry hdr ss roCache'
  let opkPkVal : FVal := optToFVal FVal.bytes (if isOpk then oEntry?.map (·.opkPk) else none)
  let hst0 : KeyIndShCrState S :=
    { vs.hst with base := { vs.hst.base with
        opkEntries := hst1.base.opkEntries, usedRecvOPK := hst1.base.usedRecvOPK,
        usedRecvNoOPK := hst1.base.usedRecvNoOPK } }
  have hOpkBranch : EvalOk oracleSem p fuel
      (.ifTrue 1 (seqList [
        .getField 25 0 3, .call 25 idMapConsumeOpk [25, 3, 4, 5], .setField 0 0 3 25,
        .mkTuple 25 [3, 4, 5], .getField 26 0 6, .mkCons 26 25 26, .setField 0 0 6 26,
        .getField 25 8 4, .mkTag 25 1 25, .mkTuple 26 [4, 5], .mkTuple 26 [3, 26], .mkTag 26 2 26])
        (seqList [
          .mkTuple 25 [3, 4, 5], .getField 26 0 7, .mkCons 26 25 26, .setField 0 0 7 26,
          .constUnit 25, .mkTag 25 0 25, .mkTuple 26 [4, 5], .mkTuple 26 [3, 26], .mkTag 26 3 26]))
      env (pure ())
      (fun _ e1 c1 =>
        EnvAgrees e1 [(0, shcrVMStateToFVal { vs with hst := hst0 }),
          (3, .nat k.val), (6, prinEntryToFVal k.val kEntry), (7, spkEntryToFVal (k.val, j.val) bEntry),
          (10, .bytes hdr.ikAPk), (11, .bytes hdr.ekAPk), (12, .nat hdr.spkId.toNat),
          (13, .nat hdr.pqspkId.toNat), (14, .bytes hdr.kemCt), (23, drKeyToFVal dk), (24, t'.toFVal),
          (25, opkPkVal), (26, sessionIdToFVal sid)] ∧
        c1.q = 0 ∧ c1.steps ≤ 32 * mOn + 55 ∧ c1.bulk ≤ 6 * mOn + 60 ∧ c1.heap ≤ 36 * mOn + 115) := by
    cases isOpk with
    | false =>
      rcases hSidInfo.2 rfl with ⟨l, rfl, hSid, _, _⟩
      refine evalOk_ifTrue_false_regs hA rfl rfl ?_
      dsimp only [seqList]
      refine evalOk_peel_regs (n := 4) (cPre := { steps := 7, bulk := 15, heap := 25 }) hA rfl ?_; intro _ hA1
      have hA1' : EnvAgrees _ [(0, shcrVMStateToFVal { vs with hst := hst0 }),
          (3, .nat k.val), (4, .nat j.val), (5, .nat l.val),
          (6, prinEntryToFVal k.val kEntry), (7, spkEntryToFVal (k.val, j.val) bEntry),
          (10, .bytes hdr.ikAPk), (11, .bytes hdr.ekAPk), (12, .nat hdr.spkId.toNat),
          (13, .nat hdr.pqspkId.toNat), (14, .bytes hdr.kemCt), (23, drKeyToFVal dk), (24, t'.toFVal)] :=
        EnvAgrees.cons (hA1.get 0 rfl) <| mkReg hA1 3 rfl <| mkReg hA1 4 rfl <| mkReg hA1 5 rfl <|
        mkReg hA1 6 rfl <| mkReg hA1 7 rfl <| mkReg hA1 10 rfl <| mkReg hA1 11 rfl <|
        mkReg hA1 12 rfl <| mkReg hA1 13 rfl <| mkReg hA1 14 rfl <| mkReg hA1 23 rfl <| mkReg hA1 24 rfl .nil
      clear hA1
      refine evalOk_block_regs hA1' rfl rfl ?_; intro _ hA2
      refine ⟨mkReg hA2 0 rfl <| mkReg hA2 3 rfl <| mkReg hA2 6 rfl <| mkReg hA2 7 rfl <|
          mkReg hA2 10 rfl <| mkReg hA2 11 rfl <| mkReg hA2 12 rfl <| mkReg hA2 13 rfl <|
          mkReg hA2 14 rfl <| mkReg hA2 23 rfl <| mkReg hA2 24 rfl <| mkReg hA2 25 rfl <|
          EnvAgrees.cons (by rw [hA2.get 26 rfl, hSid]; rfl) .nil,
        rfl,
        Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl),
        Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl),
        Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl)⟩
    | true =>
      rcases hSidInfo.1 rfl with ⟨o, oe, rfl, hSid, hO', _⟩
      have hA' := hA.rebind 8 (opkEntryToFVal (k.val, j.val, o.val) oe) (by rw [hA.get 8 rfl, hO']; rfl)
      refine evalOk_ifTrue_true_regs hA' rfl rfl ?_
      dsimp only [seqList]
      refine evalOk_peel_regs (n := 1) hA' rfl ?_; intro _ hA1
      rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
      have hOpkLen := hSt.opkLen
      have hFuelMC : vs.hst.base.opkEntries.length + 1 ≤ f' :=
        Nat.le_trans (Nat.add_le_add hOpkLen (Nat.le_of_ble_eq_true rfl)) hf'
      obtain ⟨eM, cM, hMC0, hMCv, hsM, hbM, hqM, hhM⟩ :=
        eval_mapConsumeOpkFn (oracleSem := oracleSem) hRev vs.hst.base.opkEntries k.val j.val o.val (fuel := f') hFuelMC
      refine evalOk_seq_call_pure_regs (args := [25, 3, 4, 5]) hMC rfl hA1 rfl hMC0
        (retVal := .list (hst0.base.opkEntries.map fun e => opkEntryToFVal e.1 e.2))
        (by rw [hMCv]; rfl) ?_; intro _ hA2
      refine evalOk_peel_regs (n := 5) (cPre := { steps := 8, bulk := 30, heap := 42 }) hA2 rfl ?_; intro _ hA3
      have hA3' : EnvAgrees _ [(0, shcrVMStateToFVal { vs with hst := hst0 }),
          (3, .nat k.val), (4, .nat j.val), (5, .nat o.val),
          (6, prinEntryToFVal k.val kEntry), (7, spkEntryToFVal (k.val, j.val) bEntry),
          (8, opkEntryToFVal (k.val, j.val, o.val) oe),
          (10, .bytes hdr.ikAPk), (11, .bytes hdr.ekAPk), (12, .nat hdr.spkId.toNat),
          (13, .nat hdr.pqspkId.toNat), (14, .bytes hdr.kemCt), (23, drKeyToFVal dk), (24, t'.toFVal)] :=
        EnvAgrees.cons (hA3.get 0 rfl) <| mkReg hA3 3 rfl <| mkReg hA3 4 rfl <| mkReg hA3 5 rfl <|
        mkReg hA3 6 rfl <| mkReg hA3 7 rfl <| mkReg hA3 8 rfl <| mkReg hA3 10 rfl <| mkReg hA3 11 rfl <|
        mkReg hA3 12 rfl <| mkReg hA3 13 rfl <| mkReg hA3 14 rfl <| mkReg hA3 23 rfl <| mkReg hA3 24 rfl .nil
      clear hA3
      refine evalOk_block_regs hA3' rfl rfl ?_; intro _ hA4
      refine ⟨mkReg hA4 0 rfl <| mkReg hA4 3 rfl <| mkReg hA4 6 rfl <| mkReg hA4 7 rfl <|
          mkReg hA4 10 rfl <| mkReg hA4 11 rfl <| mkReg hA4 12 rfl <| mkReg hA4 13 rfl <|
          mkReg hA4 14 rfl <| mkReg hA4 23 rfl <| mkReg hA4 24 rfl <|
          EnvAgrees.cons (by rw [hA4.get 25 rfl]; dsimp only [opkPkVal]; rw [hO']; rfl) <|
          EnvAgrees.cons (by rw [hA4.get 26 rfl, hSid]; rfl) .nil,
        by simp only [fcost_add_q, hqM, Nat.zero_add], ?_, ?_, ?_⟩
      · simp only [fcost_add_steps, List.length_cons, List.length_nil, Nat.zero_add]
        have hsM' := Nat.le_trans hsM (Nat.add_le_add (Nat.mul_le_mul_left 32 hOpkLen) (show _ ≤ 22 from Nat.le_of_ble_eq_true rfl))
        exact nle_trans [mOn]
          (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
            (Nat.add_le_add (show _ ≤ 6 from Nat.le_of_ble_eq_true rfl) hsM')
            (show _ ≤ 25 from Nat.le_of_ble_eq_true rfl)) 1) 1)
          (e1 := 1 + (1 + ((6 + (32 * nv 0 + 22)) + 25))) (e2 := 32 * nv 0 + 55)
      · simp only [fcost_add_bulk, Nat.zero_add, Nat.add_zero]
        exact Nat.add_le_add (Nat.le_trans hbM (Nat.mul_le_mul_left 6 hOpkLen))
          (show _ ≤ 60 from Nat.le_of_ble_eq_true rfl)
      · simp only [fcost_add_heap, List.length_cons, List.length_nil, Nat.zero_add]
        have hhM' := Nat.le_trans hhM (Nat.add_le_add (Nat.mul_le_mul_left 36 hOpkLen) (show _ ≤ 20 from Nat.le_of_ble_eq_true rfl))
        exact nle_trans [mOn]
          (Nat.add_le_add hhM' (show _ ≤ 90 from Nat.le_of_ble_eq_true rfl))
          (e1 := (36 * nv 0 + 20) + 90) (e2 := 36 * nv 0 + 115)
  dsimp only [accFinPostRoStmt, accFinPostRoComp, seqList]
  refine ShcrEvalBase.EvalOk.seq_step_pure hOpkBranch fun _ e1 c1 h => ?_
  rcases h with ⟨hA1, hq1, hs1, hb1, hh1⟩
  refine evalOk_peel_regs (n := 8) (cPre := { steps := 12, bulk := 45, heap := 63 }) hA1 rfl ?_; intro _ hA2a
  have hA2b : EnvAgrees _ [(0, shcrVMStateToFVal { vs with hst := hst1, roTree := t' }),
      (6, prinEntryToFVal k.val kEntry), (7, spkEntryToFVal (k.val, j.val) bEntry),
      (10, .bytes hdr.ikAPk), (11, .bytes hdr.ekAPk), (14, .bytes hdr.kemCt),
      (23, drKeyToFVal dk), (25, opkPkVal), (26, sessionIdToFVal sid)] :=
    EnvAgrees.cons (hA2a.get 0 rfl) <| mkReg hA2a 6 rfl <| mkReg hA2a 7 rfl <| mkReg hA2a 10 rfl <|
    mkReg hA2a 11 rfl <| mkReg hA2a 14 rfl <| mkReg hA2a 23 rfl <| mkReg hA2a 25 rfl <| mkReg hA2a 26 rfl .nil
  clear hA2a
  refine evalOk_peel_regs (n := 1) (cPre := { steps := 1 }) hA2b rfl ?_; intro _ hA2
  rcases fuel_succ_of_add_le hFuel with ⟨f', rfl, hf'⟩
  have hPLen := hSt.prinLen
  have hFuelFP : vs.hst.base.principals.length + 2 ≤ f' :=
    Nat.le_trans (Nat.add_le_add hPLen (Nat.le_of_ble_eq_true rfl)) hf'
  refine evalOk_seq_call_regs (args := [27, 10]) hFP rfl hA2 rfl
    (eval_findHonestPrinFn hO hC hInst vs.hst.base.principals hdr.ikAPk (fuel := f') hFuelFP)
    (retOf := fun peer? => optToFVal (fun x => prinEntryToFVal x.1 x.2) peer?)
    (fun _ _ _ h => h.1) fun peer? e3 c3 h e3' hA3 => ?_
  rcases h with ⟨_, _, hq3, hc3⟩
  refine evalOk_peel_isSome (by decide) (fun x => prinEntryToFVal x.1 x.2) peer? hA3 rfl fun _ c4a hA4a hq4a hs4a hb4a hh4a => ?_
  refine evalOk_peel_regs (n := 6) (cPre := { steps := 19, heap := 17 }) hA4a rfl ?_; intro _ hA4
  let senderHonest := peer?.isSome
  let rBase := mkAcceptRespEntry isOpk sid kEntry bEntry oEntry? hdr senderHonest dk dk
  have hSLen := hSt.sessLen
  have hFuelFPa : vs.hst.base.sessions.length + 3 ≤ f' :=
    Nat.le_trans (Nat.add_le_add hSLen (Nat.le_of_ble_eq_true rfl)) hf'
  refine evalOk_seq_call_regs (args := [25, 24]) hFPa rfl hA4 rfl
    (eval_findPartnerFn hO hC hInst hSP initSessToFVal PartnerFields.ofInit
      hasPartnerFields_init vs.hst.base.sessions (hasPartnerFields_resp rBase) (fuel := f') hFuelFPa)
    (retOf := fun found? => optToFVal initSessToFVal found?)
    (fun _ _ _ h => h.1) fun found? e5 c5 h e5' hA5 => ?_
  rcases h with ⟨_, hMem, hq5, hc5⟩
  have hFuelP : 2 ≤ f' + 1 := Nat.le_trans (Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl)) hFuel
  refine (eval_accFinPostPartner (cS := cS) (cB := cB) (cH := cH) hInst vs kEntry bEntry oEntry? hdr hFuelP hSt isOpk k j thirdVal sid
    hSidInfo hRespFresh ss dk roCache' t' hwf' hsz' hsy' hdr' hDk1 hDk2 hDk3 hAllKV
    senderHonest found? hMem e5'
    (mkReg hA5 0 rfl <| mkReg hA5 23 rfl <| mkReg hA5 24 rfl <| mkReg hA5 25 rfl <| mkReg hA5 27 rfl <| .nil)).conseq rfl ?_
  intro res eEnd c6 h; rcases h with ⟨tFin, h0Fin, hStFin, hRUFin, hq6, hc6⟩
  refine ⟨tFin, h0Fin, hStFin, hRUFin, ?_, fun {maxB} hSh hInv hHdr hk1 hk2 hb1' hb2 hb3 hb4 ho => ?_⟩
  · simp only [fcost_add_q, hq1, hq4a, Nat.zero_add, Nat.add_zero]
    have hq3' := Nat.le_trans hq3 (Nat.mul_le_mul_left 2 hPLen)
    have hq5' := Nat.le_trans hq5 (Nat.mul_le_mul_left 8 hSLen)
    exact nle_trans [mOn] (Nat.add_le_add hq3' (Nat.add_le_add hq5' hq6))
      (e1 := 2 * nv 0 + (8 * nv 0 + (0 * nv 0 + 0))) (e2 := 10 * nv 0 + 0)
  · obtain ⟨hs3, hb3', hh3⟩ := hc3 hSh hInv.maxBGe hHdr.1 (fun x hx => (hInv.prinBytes x hx).2)
    have hTBy : PartnerFields.bytesLe maxB (PartnerFields.ofResp rBase) :=
      ⟨hk2, hb2, fun pk hpk => by
        dsimp only [PartnerFields.ofResp, rBase, mkAcceptRespEntry] at hpk
        cases isOpk with
        | false => simp at hpk
        | true =>
          cases hOE : oEntry? with
          | none => simp [hOE] at hpk
          | some oe => simp [hOE] at hpk; subst hpk; exact (ho oe hOE).2,
       hb4, hHdr.1, hHdr.2.1, hHdr.2.2⟩
    have hSBy : ∀ s ∈ vs.hst.base.sessions, PartnerFields.bytesLe maxB (PartnerFields.ofInit s) := fun s hs => by
      have hb := hInv.sessBytes s hs
      exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩
    obtain ⟨hs5, hb5, hh5⟩ := hc5 hSh hInv.maxBGe hTBy hSBy
    obtain ⟨hInvFin, hs6, hb6, hh6⟩ := hc6 hSh hInv hHdr hk1 hk2 hb1' hb2 hb3 hb4 ho
    have hs3' := Nat.le_trans hs3 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hPLen) 12)
    have hb3'' := Nat.le_trans hb3' (Nat.mul_le_mul_right _ hPLen)
    have hh3' := Nat.le_trans hh3 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hPLen) 12)
    have hs5' := Nat.le_trans hs5 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSLen) 12)
    have hb5' := Nat.le_trans hb5 (Nat.mul_le_mul_right _ hSLen)
    have hh5' := Nat.le_trans hh5 (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSLen) 12)
    have hb1m : 6 * mOn ≤ mOn * maxB := by
      have h6 : 6 ≤ maxB := Nat.le_trans (Nat.le_of_ble_eq_true rfl) hInv.maxBGe
      rw [Nat.mul_comm 6 mOn]; exact Nat.mul_le_mul_left mOn h6
    have hb1'' := Nat.le_trans hb1 (Nat.add_le_add_right hb1m 60)
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons,
      List.length_nil, hb4a, Nat.zero_add, Nat.add_zero]
    have hStTail : c4a.steps + (19 + ((4 + c5.steps) + c6.steps)) ≤
        8 * mOn * primUnitStep cS maxB + 95 * mOn + 230 :=
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add hs4a (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hs5' 4) hs6) 19))
        (e1 := 6 + (19 + ((4 + (nv 0 * (8 * nv 1 + 95) + 12)) + ((0 * nv 0 + 0) * nv 1 + 0 * (200 * nv 2) + 0 * nv 0 + 180))))
        (e2 := 8 * nv 0 * nv 1 + 95 * nv 0 + 230)
    have hHpTail : c4a.heap + (17 + (c5.heap + c6.heap)) ≤
        8 * mOn * primUnitHeap cH maxB + 95 * mOn + 320 :=
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hh4a (Nat.add_le_add_left (Nat.add_le_add hh5' hh6) 17))
        (e1 := 8 + (17 + ((nv 0 * (8 * nv 1 + 95) + 12) + ((0 * nv 0 + 0) * nv 1 + 0 * (140 * nv 2) + 0 * nv 0 + 0 * nv 3 + 260))))
        (e2 := 8 * nv 0 * nv 1 + 95 * nv 0 + 320)
    exact ⟨hInvFin,
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add hs1 (Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.add_le_add (Nat.add_le_add_left hs3' 4) hStTail) 1) 12))
        (e1 := (32 * nv 0 + 55) + (12 + (1 + ((4 + (nv 0 * (2 * nv 1 + 20) + 12)) + (8 * nv 0 * nv 1 + 95 * nv 0 + 230)))))
        (e2 := (10 * nv 0 + 0) * nv 1 + 0 * (200 * nv 2) + 185 * nv 0 + 350),
      nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hb1'' (Nat.add_le_add_left (Nat.add_le_add hb3'' (Nat.add_le_add hb5' hb6)) 45))
        (e1 := (nv 0 * nv 3 + 60) + (45 + (nv 0 * (2 * nv 1 + nv 3) + (nv 0 * (8 * nv 1 + 7 * nv 3) +
          ((0 * nv 0 + 0) * nv 1 + (0 * (4 * nv 2) + 0 * nv 0 + 0) * nv 3 + 100)))))
        (e2 := (10 * nv 0 + 0) * nv 1 + (0 * (4 * nv 2) + 9 * nv 0 + 0) * nv 3 + 300),
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hh1 (Nat.add_le_add_left (Nat.add_le_add hh3' hHpTail) 63))
        (e1 := (36 * nv 0 + 115) + (63 + ((nv 0 * (2 * nv 1 + 20) + 12) + (8 * nv 0 * nv 1 + 95 * nv 0 + 320))))
        (e2 := (10 * nv 0 + 0) * nv 1 + 0 * (140 * nv 2) + 190 * nv 0 + 0 * nv 3 + 680)⟩

theorem eval_accFinPostDh4 (hO : HandlesPrimOracle emitPrim oracleSem qCost)
    (hC : PrimCostBounded qCost cS cB cH) {p : FProg}
    (hAvl : HasAvlFns p avlBaseId) (hInst : CryptoInstalled cryptoBaseId p)
    (hRev : p[idRevList]? = some revListFn) (hFP : p[idFindHonestPrin]? = some findHonestPrinFn)
    (hSP : p[idSessionPartner]? = some sessionPartnerFn) (hFPa : p[idFindPartner]? = some findPartnerFn)
    (hMC : p[idMapConsumeOpk]? = some mapConsumeOpkFn) (hER : p[idEvalRo]? = some evalRoFn)
    {S : Setup} {mOn mOff fuel : Nat} (hFuel : mOn + 2 * Nat.log2 (mOff + mOn + 1) + 7 ≤ fuel)
    (vs : ShcrVMState S) (hSt : ShcrVMStructInv S mOn mOff vs)
    (isOpk : Bool) (k : Fin S.N_id) (j : Fin S.N_recv) (thirdVal : Nat) (sid : SessionId S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry)
    (hdr : HandshakeHdr)
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, ∃ oe, thirdVal = o.val ∧ sid = .recvOPK k j o ∧
                  oEntry? = some oe ∧ (k.val, j.val, o.val) ∉ vs.hst.base.usedRecvOPK) ∧
                (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l ∧
                  oEntry? = none ∧ (k.val, j.val, l.val) ∉ vs.hst.base.usedRecvNoOPK))
    (hRespFresh : ∀ r ∈ vs.hst.base.respSessions, r.sid ≠ sid)
    (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes)
    (hDh1 : EmitShort emitPrim → dh1.length ≤ 2 ^ 14)
    (hDh2 : EmitShort emitPrim → dh2.length ≤ 2 ^ 14)
    (hDh3 : EmitShort emitPrim → dh3.length ≤ 2 ^ 14)
    (hDh4 : EmitShort emitPrim → ∀ d4, dh4? = some d4 → d4.length ≤ 2 ^ 14)
    (env : FEnv)
    (h0 : env 0 = shcrVMStateToFVal vs) (h1 : env 1 = .bool isOpk)
    (h3 : env 3 = .nat k.val) (h4 : env 4 = .nat j.val) (h5 : env 5 = .nat thirdVal)
    (h6 : env 6 = prinEntryToFVal k.val kEntry) (h7 : env 7 = spkEntryToFVal (k.val, j.val) bEntry)
    (h8 : env 8 = opkOptToFVal k.val j.val thirdVal oEntry?)
    (h10 : env 10 = .bytes hdr.ikAPk) (h11 : env 11 = .bytes hdr.ekAPk)
    (h12 : env 12 = .nat hdr.spkId.toNat) (h13 : env 13 = .nat hdr.pqspkId.toNat)
    (h14 : env 14 = .bytes hdr.kemCt)
    (h18 : env 18 = .bytes dh1) (h19 : env 19 = .bytes dh2) (h20 : env 20 = .bytes dh3)
    (h21 : env 21 = optToFVal FVal.bytes dh4?) :
    EvalOk oracleSem p fuel accFinPostDh4Stmt env
      (accFinPostDh4Comp emitPrim vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr dh1 dh2 dh3 dh4?)
      (AccFinPost emitPrim cS cB cH mOn mOff 1 10 1 185 600 9 20 300 190 25 880 vs kEntry bEntry oEntry? hdr) := by
  have hA0 : EnvAgrees env [(0, shcrVMStateToFVal vs), (1, .bool isOpk), (3, .nat k.val),
      (4, .nat j.val), (5, .nat thirdVal), (6, prinEntryToFVal k.val kEntry),
      (7, spkEntryToFVal (k.val, j.val) bEntry), (8, opkOptToFVal k.val j.val thirdVal oEntry?),
      (10, .bytes hdr.ikAPk), (11, .bytes hdr.ekAPk), (12, .nat hdr.spkId.toNat),
      (13, .nat hdr.pqspkId.toNat), (14, .bytes hdr.kemCt), (18, .bytes dh1), (19, .bytes dh2),
      (20, .bytes dh3), (21, optToFVal FVal.bytes dh4?)] :=
    EnvAgrees.cons h0 <| EnvAgrees.cons h1 <| EnvAgrees.cons h3 <| EnvAgrees.cons h4 <|
    EnvAgrees.cons h5 <| EnvAgrees.cons h6 <| EnvAgrees.cons h7 <| EnvAgrees.cons h8 <|
    EnvAgrees.cons h10 <| EnvAgrees.cons h11 <| EnvAgrees.cons h12 <| EnvAgrees.cons h13 <|
    EnvAgrees.cons h14 <| EnvAgrees.cons h18 <| EnvAgrees.cons h19 <| EnvAgrees.cons h20 <|
    EnvAgrees.cons h21 .nil
  dsimp only [accFinPostDh4Stmt, accFinPostDh4Comp, seqList]
  refine evalOk_peel_regs (n := 1) hA0 rfl ?_; intro e1 hA1
  have hFuel1 : 1 ≤ fuel := Nat.le_trans (Nat.le_add_left_of_le (Nat.le_of_ble_eq_true rfl)) hFuel
  refine ShcrEvalBase.EvalOk.seq_step
    (eval_call_kemDecaps hO hC hInst (fuel := fuel) hFuel1 22 22 14 e1 bEntry.pqspkSk hdr.kemCt (hA1.get 22 rfl) (hA1.get 14 rfl))
    fun ss? e2 c2 h => ?_
  rcases h with ⟨he2, hSup, hq2, hc2⟩
  subst he2
  have hA2 := hA1.update 22 (primAnsToFVal (.kemDecaps bEntry.pqspkSk hdr.kemCt) ss?)
  cases ss? with
  | none =>
    refine evalOk_peel_regs (n := 3) hA2 rfl ?_; intro _ hA3
    refine evalOk_ifTrue_false_regs hA3 rfl rfl ?_
    refine evalOk_block_regs hA3 rfl rfl ?_; intro _ hA4
    refine ⟨vs.roTree, hA4.get 0 rfl, hSt.mono (Nat.le_succ _) (Nat.le_refl _), id,
      by simp only [fcost_add_q, Nat.zero_add, Nat.add_zero]; exact Nat.le_add_left_of_le hq2,
      fun {maxB} _ hInv hHdr _ _ _ _ hb3 _ _ => ?_⟩
    obtain ⟨hs2, hb2, hh2⟩ := hc2 hInv.maxBGe hb3 hHdr.2.2
    simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero]
    exact ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _),
      nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
        (Nat.add_le_add_left (Nat.add_le_add hs2 (show _ ≤ 30 from Nat.le_of_ble_eq_true rfl)) 1)
        (e1 := 1 + (nv 1 + 30)) (e2 := (10 * nv 0 + 1) * nv 1 + 1 * (200 * nv 2) + 185 * nv 0 + 600),
      nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB] hb2
        (e1 := nv 1) (e2 := (10 * nv 0 + 1) * nv 1 + (1 * (4 * nv 2) + 9 * nv 0 + 20) * nv 3 + 300),
      nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
        (Nat.add_le_add hh2 (show _ ≤ 35 from Nat.le_of_ble_eq_true rfl))
        (e1 := nv 1 + 35) (e2 := (10 * nv 0 + 1) * nv 1 + 1 * (140 * nv 2) + 190 * nv 0 + 25 * nv 3 + 880)⟩
  | some ss =>
    refine evalOk_peel_regs (n := 3) hA2 rfl ?_; intro _ hA3
    refine evalOk_ifTrue_true_regs hA3 rfl rfl ?_
    dsimp only [seqList]
    refine evalOk_peel_regs (n := 1) hA3 rfl ?_; intro e4 hA4
    refine ShcrEvalBase.EvalOk.seq_step_pure
      (eval_call_buildSecrets (oracleSem := oracleSem) hInst (fuel := fuel) hFuel1 23 18 19 20 21 22 e4
        dh1 dh2 dh3 dh4? ss (hA4.get 18 rfl) (hA4.get 19 rfl) (hA4.get 20 rfl) (hA4.get 21 rfl) (hA4.get 22 rfl))
      fun sec e5 c5 h => ?_
    rcases h with ⟨hSecEq, he5, hq5, hc5⟩
    subst hSecEq; subst he5
    have hA5 := hA4.update 23 (.bytes (buildSecrets dh1 dh2 dh3 dh4? ss))
    refine evalOk_peel_regs (n := 1) hA5 rfl ?_; intro e6 hA6
    have hFuelRo : vs.roTree.height + 4 ≤ fuel :=
      Nat.le_trans (Nat.add_le_add_right hSt.roHeight_le 4)
        (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add (Nat.le_add_left _ mOn) (Nat.le_of_ble_eq_true rfl)) hFuel)
    refine ShcrEvalBase.EvalOk.seq_step
      (eval_call_evalRo (oracleSem := oracleSem) hAvl hInst hER (fuel := fuel) 24 24 23 e6
        vs.roTree vs.hst.base.roCache (buildSecrets dh1 dh2 dh3 dh4? ss) (hA6.get 24 rfl) (hA6.get 23 rfl)
        hSt.roWf hSt.roSync hSt.roAllDRKey hFuelRo)
      fun roRes e7 c7 h => ?_
    rcases h with ⟨t', he7, hwf', hsz', hsy', hdr', hAllKV', hDk1, hDk2, hDk3, hq7, hs7, hb7, hh7⟩
    subst he7; rcases roRes with ⟨dk, roCache'⟩
    have hA7 := hA6.update 24 (.tuple [drKeyToFVal dk, t'.toFVal])
    refine evalOk_peel_regs (n := 2) hA7 rfl ?_; intro e8 hA8
    have hAllKVFn : EmitShort emitPrim → ∀ {maxB : Nat}, ShcrVMInv S mOn mOff maxB vs →
        t'.AllKV fun q v => q.length ≤ maxB ∧ ∃ d, v = drKeyToFVal d ∧ d.rootKey.length = 32 ∧ d.chainKey.length = 32 ∧ d.pqrKey.length = 32 :=
      fun hSh {maxB} hInv =>
        hAllKV' (buildSecrets_len_le_maxB (hDh1 hSh) (hDh2 hSh) (hDh3 hSh) (hDh4 hSh)
          (shortAns_kemDecaps_len (hSh (.kemDecaps bEntry.pqspkSk hdr.kemCt) (some ss) hSup)) hInv.maxBGe) hInv.roAllKV
    have hFuelPostRo : mOn + 5 ≤ fuel :=
      Nat.le_trans (Nat.add_le_add (Nat.le_add_right mOn _) (Nat.le_of_ble_eq_true rfl)) hFuel
    refine (eval_accFinPostRo hO hC hInst hRev hFP hSP hFPa hMC vs kEntry bEntry oEntry? hdr
      hFuelPostRo hSt isOpk k j thirdVal sid hSidInfo hRespFresh ss dk roCache'
      t' hwf' hsz' hsy' hdr' hDk1 hDk2 hDk3 hAllKVFn e8
      (mkReg hA8 0 rfl <| mkReg hA8 1 rfl <| mkReg hA8 3 rfl <| mkReg hA8 4 rfl <| mkReg hA8 5 rfl <|
        mkReg hA8 6 rfl <| mkReg hA8 7 rfl <| mkReg hA8 8 rfl <| mkReg hA8 10 rfl <| mkReg hA8 11 rfl <|
        mkReg hA8 12 rfl <| mkReg hA8 13 rfl <| mkReg hA8 14 rfl <| mkReg hA8 23 rfl <| mkReg hA8 24 rfl <| .nil)).conseq rfl ?_
    intro res eEnd c8 h; rcases h with ⟨tFin, h0Fin, hStFin, hRUFin, hq8, hc8⟩
    refine ⟨tFin, h0Fin, hStFin, hRUFin, ?_, fun {maxB} hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
    · simp only [fcost_add_q, hq5, hq7, Nat.zero_add, Nat.add_zero]
      exact nle_trans [mOn] (Nat.add_le_add hq2 hq8) (e1 := 1 + (10 * nv 0 + 0)) (e2 := 10 * nv 0 + 1)
    · have hM := hInv.maxBGe
      have hss := shortAns_kemDecaps_len (hSh (.kemDecaps bEntry.pqspkSk hdr.kemCt) (some ss) hSup)
      have hSecLe := buildSecrets_len_le_maxB (hDh1 hSh) (hDh2 hSh) (hDh3 hSh) (hDh4 hSh) hss hM
      obtain ⟨hs2, hb2', hh2⟩ := hc2 hM hb3 hHdr.2.2
      obtain ⟨hs5, hb5, hh5⟩ := hc5 hM
        (le_maxB_of_le_pow14 hM (hDh1 hSh)) (le_maxB_of_le_pow14 hM (hDh2 hSh))
        (le_maxB_of_le_pow14 hM (hDh3 hSh)) (fun d4 hd4 => le_maxB_of_le_pow14 hM (hDh4 hSh d4 hd4))
        (le_maxB_of_le_pow14 hM hss)
      have hb7' := Nat.le_trans hb7 (Nat.mul_le_mul_left _ hSecLe)
      obtain ⟨hInvFin, hs8, hb8, hh8⟩ := hc8 hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
      simp only [fcost_add_steps, fcost_add_bulk, fcost_add_heap, Nat.zero_add, Nat.add_zero]
      have hStRo : ∀ k1 k2 : Nat, k1 ≤ 4 → k2 ≤ 6 →
          c5.steps + (k1 + (c7.steps + (k2 + c8.steps))) ≤
          10 * mOn * primUnitStep cS maxB + 200 * (vs.roTree.height + 1) + 185 * mOn + 560 := fun k1 k2 hk1 hk2 =>
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add hs5 (Nat.add_le_add hk1 (Nat.add_le_add hs7 (Nat.add_le_add hk2 hs8))))
          (e1 := 55 + (4 + ((200 * nv 2 + 140) + (6 + ((10 * nv 0 + 0) * nv 1 + 0 * (200 * nv 2) + 185 * nv 0 + 350)))))
          (e2 := 10 * nv 0 * nv 1 + 200 * nv 2 + 185 * nv 0 + 560)
      exact ⟨hInvFin,
        nle_trans [mOn, primUnitStep cS maxB, vs.roTree.height + 1]
          (Nat.add_le_add_left (Nat.add_le_add hs2 (Nat.add_le_add (show _ ≤ 12 from Nat.le_of_ble_eq_true rfl)
            (Nat.add_le_add_left (Nat.add_le_add_left
              (hStRo _ _ (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)) 1) 1))) 1)
          (e1 := 1 + (nv 1 + (12 + (1 + (1 + (10 * nv 0 * nv 1 + 200 * nv 2 + 185 * nv 0 + 560))))))
          (e2 := (10 * nv 0 + 1) * nv 1 + 1 * (200 * nv 2) + 185 * nv 0 + 600),
        nle_trans [mOn, primUnitBulk cB maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add hb2' (Nat.add_le_add hb5 (Nat.add_le_add hb7' hb8)))
          (e1 := nv 1 + (20 * nv 3 + (4 * nv 2 * nv 3 + ((10 * nv 0 + 0) * nv 1 + (0 * (4 * nv 2) + 9 * nv 0 + 0) * nv 3 + 300))))
          (e2 := (10 * nv 0 + 1) * nv 1 + (1 * (4 * nv 2) + 9 * nv 0 + 20) * nv 3 + 300),
        nle_trans [mOn, primUnitHeap cH maxB, vs.roTree.height + 1, maxB]
          (Nat.add_le_add hh2 (Nat.add_le_add (show _ ≤ 12 from Nat.le_of_ble_eq_true rfl)
            (Nat.add_le_add hh5 (Nat.add_le_add hh7 hh8))))
          (e1 := nv 1 + (12 + (25 * nv 3 + ((140 * nv 2 + 140) +
            ((10 * nv 0 + 0) * nv 1 + 0 * (140 * nv 2) + 190 * nv 0 + 0 * nv 3 + 680)))))
          (e2 := (10 * nv 0 + 1) * nv 1 + 1 * (140 * nv 2) + 190 * nv 0 + 25 * nv 3 + 880)⟩

theorem add_prim_step {S : Setup}
    {mOn mOff qK qC1 qC2 sM sC1 sC2 bM bC bX1 bX2 hM hB hC1 hC2 : Nat}
    {vs : ShcrVMState S} {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {oEntry? : Option OpkEntry} {hdr : HandshakeHdr}
    {res : KeyIndResponse × KeyIndShCrState S} {e' : FEnv} {c1 c2 : FCost}
    (hq1 : c1.q ≤ 1)
    (hc1 : ∀ {maxB : Nat}, EmitShort emitPrim → ShcrVMInv S mOn mOff maxB vs →
      hdrBytesLe maxB hdr → kEntry.secIKA0.length ≤ maxB → bEntry.spkSk.length ≤ maxB →
      (∀ oe, oEntry? = some oe → oe.opkSk.length ≤ maxB) →
      c1.steps ≤ primUnitStep cS maxB ∧ c1.bulk ≤ primUnitBulk cB maxB ∧ c1.heap ≤ primUnitHeap cH maxB)
    (h2 : AccFinPost emitPrim cS cB cH mOn mOff 1 qK qC1 sM sC1 bM bC bX1 hM hB hC1 vs kEntry bEntry oEntry? hdr res e' c2)
    (hqEq : qC2 = qC1 + 1) (hs : sC1 ≤ sC2) (hb : bX1 ≤ bX2) (hh : hC1 ≤ hC2) :
    AccFinPost emitPrim cS cB cH mOn mOff 1 qK qC2 sM sC2 bM bC bX2 hM hB hC2 vs kEntry bEntry oEntry? hdr res e' (c1 + c2) := by
  rcases h2 with ⟨t', h0, hSt, hRU, hq2, hc2⟩
  have hQ : qK * mOn + qC2 = (qK * mOn + qC1) + 1 := by rw [hqEq, ← Nat.add_assoc]
  refine ⟨t', h0, hSt, hRU,
    by rw [fcost_add_q, Nat.add_comm c1.q c2.q, hQ]; exact Nat.add_le_add hq2 hq1,
    fun {maxB} hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho => ?_⟩
  obtain ⟨hs1, hb1', hh1⟩ := hc1 hSh hInv hHdr hk1 hb1 (fun oe h => (ho oe h).1)
  obtain ⟨hInv', hs2, hb2', hh2⟩ := hc2 hSh hInv hHdr hk1 hk2 hb1 hb2 hb3 hb4 ho
  exact ⟨hInv',
    by rw [fcost_add_steps, hQ]
       exact nle_trans [qK * mOn + qC1, primUnitStep cS maxB, 200 * (vs.roTree.height + 1), sM * mOn, sC2]
         (Nat.add_le_add hs1 (Nat.le_trans hs2 (Nat.add_le_add_left hs _)))
         (e1 := nv 1 + (nv 0 * nv 1 + 1 * nv 2 + nv 3 + nv 4))
         (e2 := (nv 0 + 1) * nv 1 + 1 * nv 2 + nv 3 + nv 4),
    by rw [fcost_add_bulk, hQ]
       exact nle_trans [qK * mOn + qC1, primUnitBulk cB maxB, (1 * (4 * (vs.roTree.height + 1)) + bM * mOn + bC) * maxB, bX2]
         (Nat.add_le_add hb1' (Nat.le_trans hb2' (Nat.add_le_add_left hb _)))
         (e1 := nv 1 + (nv 0 * nv 1 + nv 2 + nv 3))
         (e2 := (nv 0 + 1) * nv 1 + nv 2 + nv 3),
    by rw [fcost_add_heap, hQ]
       exact nle_trans [qK * mOn + qC1, primUnitHeap cH maxB, 140 * (vs.roTree.height + 1), hM * mOn, hB * maxB, hC2]
         (Nat.add_le_add hh1 (Nat.le_trans hh2 (Nat.add_le_add_left hh _)))
         (e1 := nv 1 + (nv 0 * nv 1 + 1 * nv 2 + nv 3 + nv 4 + nv 5))
         (e2 := (nv 0 + 1) * nv 1 + 1 * nv 2 + nv 3 + nv 4 + nv 5)⟩

end EvalAcceptFinish

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrAcceptPostRoEval
