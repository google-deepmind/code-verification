/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers
import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitFinish
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow -- proof-setup: allow-public-import

/-!
# FunVM KeyInd `Gdh` Query Dispatch Evaluation (`gdhHandleFn`, fn `79`)

Proves exact monadic evaluation (`eval_gdhHandleFn`) of the 14-way `KeyIndQuery` dispatcher
`gdhHandleFn` (`79`), preserving `GdhVMStructInv`, `GdhRespUsedInv`, `GdhVMInv`, `GdhSimRel`, and
`FVal.fitsW w`, with split RO (`gdhRoMaxCost`, zero `mOn * maxB` bulk term) vs online
(`gdhOnMaxCost`) cost bounds.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle

open _root_.SignalPqxdh (Bytes DdhQuery DRKey HandshakeHdr KeyIndQuery KeyIndResponse OpkEntry PreKeyBundleInput PrimQuery QueryBudget SessionId Setup SigQuery primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.SignalPqxdh.Security.FgGapDh (FgPatchEntry FgPoS parseRoSecrets)
open MainSecurity (Fits)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FFunc FProg FStmt FVal FVar OracleHandler evalPureAtom mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (drKeyToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (HandlesSigDdhOracle guardDdhSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (keyIndQueryToFVal keyIndRespToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk evalFStmt_of_evalPureAtom)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort fcost_add_q primUnitBulk primUnitHeap primUnitStep)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEntryEval (isRoQuery keyIndRespToFVal_fitsW queryBytesLe respBytesLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhProg (GdhCfg gdhFProg gdhHandleFn idGdhHandleAccept idGdhHandleCorruptIK idGdhHandleGenOPK idGdhHandleGenSPK idGdhHandleInitPrin idGdhHandleInitiate idGdhHandleRegisterKey idGdhHandleRevealSess idGdhHandleRevealSpkSk idGdhHandleRoQuery idGdhHandleTestSess mkGdhNone)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalBase (EmitShortSig GdhVMInv GdhVMState GdhVMStructInv SigDdhCostBounded gdhFProg_get_handleAccept gdhFProg_get_handleCorruptIK gdhFProg_get_handleGenOPK gdhFProg_get_handleGenSPK gdhFProg_get_handleInitPrin gdhFProg_get_handleInitiate gdhFProg_get_handleRegisterKey gdhFProg_get_handleRevealSess gdhFProg_get_handleRevealSpkSk gdhFProg_get_handleRoQuery gdhFProg_get_handleTestSess gdhVMStateToFVal gdhVMStateToFVal_fitsW nv)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalCoreHelpers (CostLe)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalPatchHelpers (ddhEqOptSpec ddhEqSpec fgEntryMatchesSpec fgFindMatchSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhRoShadow (GdhSimRel IsParsedRoEntry ddhEqOptPure ddhEqPure fgEntryMatchesPure fgFindMatchPure gdhSimRel_insertParsed gdhSimRel_insertSess gdhSimRel_insertUnparsed gdhSimRel_pushAdvCands gdhSimRel_sameShadow guardedDdh)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalKeyHandlers (eval_gdhHandleCorruptIKFn eval_gdhHandleInitPrinFn eval_mkGdhNone gdhHandleCorruptIKSpec gdhHandleInitPrinSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalGenSpk (eval_gdhHandleGenSPKFn gdhHandleGenSPKSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalOpkRegHandlers (eval_gdhHandleGenOPKFn eval_gdhHandleRegisterKeyFn eval_gdhHandleRevealSpkSkFn gdhHandleGenOPKSpec gdhHandleRegisterKeySpec gdhHandleRevealSpkSkSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalSessHandlers (eval_gdhHandleRevealSessFn eval_gdhHandleTestSessFn gdhHandleRevealSessSpec gdhHandleTestSessSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoHelpers (evalOk_seq_pureStmt pushParsedRoState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalRoQuery (eval_gdhHandleRoQueryFn gdhHandleRoQuerySpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitTail (applyOptFgEntry gdhInitFinishSpec pushInitFgEntry pushInitSessState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalInitHandshake (eval_gdhHandleInitiateFn gdhHandleInitiateSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptTail (GdhRespUsedInv gdhAcceptFinishSpec pushAcceptRespState)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalAcceptHandshake (eval_gdhHandleAcceptFn gdhAcceptPostSenderSpec gdhHandleAcceptSpec)

public section

/-- Exact monadic specification matching `gdhHandleFn` (`79`) across all 14 `KeyIndQuery` arms. -/
@[expose] def gdhHandleSpec {ι : Type} {W : OracleSpec ι}
    (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    (emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool)
    (cfg : GdhCfg) (b : QueryBudget) {S : Setup} (vs : GdhVMState S) (gq : KeyIndQuery S) :
    OracleComp (unifSpec + W) (KeyIndResponse × GdhVMState S) :=
  match gq with
  | .initPrin u => gdhHandleInitPrinSpec emitPrim cfg b vs u
  | .corruptIK u => gdhHandleCorruptIKSpec vs u
  | .genSPK u j => gdhHandleGenSPKSpec emitPrim emitSig cfg b vs u j
  | .genOPK u j o => gdhHandleGenOPKSpec emitPrim cfg b vs u j o
  | .initiateOPK u i bundle =>
    gdhHandleInitiateSpec emitPrim emitDdh cfg b vs true (.sendOPK u i) u bundle
  | .initiateNoOPK u i bundle =>
    gdhHandleInitiateSpec emitPrim emitDdh cfg b vs false (.sendNoOPK u i) u bundle
  | .acceptOPK k j o hdr =>
    gdhHandleAcceptSpec emitPrim emitDdh cfg.opkMode vs true k j o.val (.recvOPK k j o) hdr
  | .acceptNoOPK k j l hdr =>
    gdhHandleAcceptSpec emitPrim emitDdh cfg.opkMode vs false k j l.val (.recvNoOPK k j l) hdr
  | .testSession sid => gdhHandleTestSessSpec vs sid
  | .roQuery secrets => gdhHandleRoQuerySpec emitPrim emitDdh cfg vs secrets
  | .revealDhSecrets => pure (.noneResp, vs)
  | .revealSessionKey sid => gdhHandleRevealSessSpec vs sid
  | .registerKey sk => gdhHandleRegisterKeySpec emitPrim vs sk
  | .revealSpkSk u j => gdhHandleRevealSpkSkSpec vs u j

/-- Split per-query RO cost bound for `gdhHandleFn` (zero `mOn * maxB` term in bulk). -/
@[expose] def gdhRoMaxCost (cS cB cH mOn h maxB : Nat) : FCost :=
  { q := 4 * mOn + 4
    steps := mOn * (6960 * cS + 300) + 200 * (h + 1) + 526724 * cS + 460
    bulk := mOn * (6960 * cB + 320) + 4 * (h + 1) * maxB + 526724 * cB + 340
    heap := mOn * (6960 * cH + 324) + 140 * (h + 1) + 526724 * cH + 800 }

/-- Split per-query online cost bound for `gdhHandleFn` dominating all 13 online arms. -/
@[expose] def gdhOnMaxCost (cS cB cH mOn mOff maxB : Nat) : FCost :=
  { q := 4 * mOff + 21 * mOn + 16
    steps := (23 * mOn + 19) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 440 * mOn + 1440
    bulk := (23 * mOn + 19) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 16 * mOn * maxB + 6 * maxB + 240
    heap := (23 * mOn + 19) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 430 * mOn + 2 * maxB + 1540 }

/-- Split per-query `FCost` bound for `gdhHandleFn` keyed by `isRoQuery gq`. -/
@[expose] def gdhHandleMaxCost {S : Setup} (cS cB cH mOn mOff maxB : Nat) (gq : KeyIndQuery S) : FCost :=
  if isRoQuery gq then gdhRoMaxCost cS cB cH mOn (2 * Nat.log2 (mOff + 1) + 1) maxB
  else gdhOnMaxCost cS cB cH mOn mOff maxB

/-- Required `evalFStmt` fuel for `gdhHandleFn` keyed by `isRoQuery gq`. -/
@[expose] def gdhHandleFuel {S : Setup} (mOn mOff : Nat) (gq : KeyIndQuery S) : Nat :=
  if isRoQuery gq then max (mOn + 5) (2 * Nat.log2 (mOff + 1) + 6)
  else mOff + mOn + 6

/-- Word-width fit for the `(state, response)` tuple returned by `gdhHandleFn`. -/
theorem gdhHandleRet_fitsW {S : Setup} {w mOn mOff maxB : Nat}
    {vs : GdhVMState S} {resp : KeyIndResponse}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hB : Fits w maxB) (hM : Fits w (mOn + mOff + 1))
    (hInv : GdhVMInv S mOn mOff maxB vs) (hResp : respBytesLe maxB resp) :
    (FVal.tuple [gdhVMStateToFVal vs, keyIndRespToFVal resp]).fitsW w :=
  ⟨Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw),
    gdhVMStateToFVal_fitsW hw hS hB hM hInv,
    keyIndRespToFVal_fitsW hw hB hResp, trivial⟩

section SupportInvs

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}

private def SameShadowAndResp {S : Setup} (vs vs' : GdhVMState S) : Prop :=
  (vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up) ∧
  (vs'.advCands = vs.advCands ∧ vs'.stA.st1.sim.advRoLog = vs.stA.st1.sim.advRoLog) ∧
  (vs'.roCache = vs.roCache ∧ vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache) ∧
  (vs'.stA.st1.sim.fgL = vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL) ∧
  (vs'.stA.st1.sim.base.usedRecvOPK = vs.stA.st1.sim.base.usedRecvOPK ∧
   vs'.stA.st1.sim.base.usedRecvNoOPK = vs.stA.st1.sim.base.usedRecvNoOPK ∧
   ∀ r ∈ vs'.stA.st1.sim.base.respSessions, ∃ r0 ∈ vs.stA.st1.sim.base.respSessions, r.sid = r0.sid)

private theorem sameShadowAndResp_refl {S : Setup} (vs : GdhVMState S) : SameShadowAndResp vs vs :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, fun r hr => ⟨r, hr, rfl⟩⟩⟩

private theorem sameShadowAndResp_respUsed {S : Setup} {vs vs' : GdhVMState S}
    (h : SameShadowAndResp vs vs') (hRU : GdhRespUsedInv vs) : GdhRespUsedInv vs' := by
  intro r hr; rcases h.2.2.2.2.2.2 r hr with ⟨r0, hr0, hSid⟩
  rw [hSid, h.2.2.2.2.1, h.2.2.2.2.2.1]; exact hRU r0 hr0

private theorem supp_pure {α : Type} {a b : α}
    (h : b ∈ support (pure a : OracleComp (unifSpec + W) α)) : b = a := by
  simpa only [mem_support_pure_iff] using h

private theorem supp_ite_pure_snd {α β : Type} {c : Bool} {a1 a2 : α} {b : β} {res : α × β}
    (h : res ∈ support (if c = true then pure (a1, b) else pure (a2, b) : OracleComp (unifSpec + W) (α × β))) :
    res.2 = b := by
  cases c with
  | true => exact congrArg Prod.snd (supp_pure h)
  | false => exact congrArg Prod.snd (supp_pure h)

private theorem supp_bind {α β : Type} {m : OracleComp (unifSpec + W) α}
    {f : α → OracleComp (unifSpec + W) β} {y : β}
    (h : y ∈ support (m >>= f)) : ∃ x ∈ support m, y ∈ support (f x) := by
  simpa only [mem_support_bind_iff] using h

private theorem gdhHandleInitiateSpec_support_cases {cfg : GdhCfg} {b : QueryBudget} {S : Setup}
    {vs : GdhVMState S} {hasOpk : Bool} {sid : SessionId S} {u : Fin S.N_id}
    {bundle : PreKeyBundleInput} {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhHandleInitiateSpec emitPrim emitDdh cfg b vs hasOpk sid u bundle)) :
    res = (.noneResp, vs) ∨
    ∃ pe ekASk ekAPk ss kemCt isHonest fresh,
      res ∈ support (gdhInitFinishSpec emitPrim emitDdh vs hasOpk sid pe bundle ekASk ekAPk ss kemCt isHonest fresh) := by
  dsimp only [gdhHandleInitiateSpec] at hMem
  split at hMem; swap; · exact Or.inl (supp_pure hMem)
  split at hMem; · exact Or.inl (supp_pure hMem)
  split at hMem; · exact Or.inl (supp_pure hMem)
  rcases supp_bind hMem with ⟨koskOk, _, hK⟩
  cases koskOk with
  | false => exact Or.inl (supp_pure hK)
  | true =>
    rcases supp_bind hK with ⟨_, _, h1⟩; rcases supp_bind h1 with ⟨_, _, h2⟩
    rcases supp_bind h2 with ⟨_, _, h3⟩; rcases supp_bind h3 with ⟨sigOk, _, hSig⟩
    cases sigOk with
    | false => exact Or.inl (supp_pure hSig)
    | true =>
      rcases supp_bind hSig with ⟨enc?, _, hEnc⟩
      cases enc? with
      | none => exact Or.inl (supp_pure hEnc)
      | some sc => rcases supp_bind hEnc with ⟨_, _, hFin⟩; exact Or.inr ⟨_, _, _, sc.1, sc.2, _, _, hFin⟩

private theorem gdhAcceptPostSenderSpec_support_cases {opkMode : Bool} {S : Setup} {vs : GdhVMState S}
    {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    {hdr : HandshakeHdr} {senderHonest senderOk : Bool} {res : KeyIndResponse × GdhVMState S}
    (hPost : res ∈ support (gdhAcceptPostSenderSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid hdr senderHonest senderOk)) :
    res = (.noneResp, vs) ∨
    ∃ kEntry bEntry oEntry? ss dh4Check,
      res ∈ support (gdhAcceptFinishSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check senderHonest) := by
  dsimp only [gdhAcceptPostSenderSpec] at hPost
  split at hPost; · exact Or.inl (supp_pure hPost)
  split at hPost; · exact Or.inl (supp_pure hPost)
  rename_i _ _ kEntry _
  split at hPost; · exact Or.inl (supp_pure hPost)
  rename_i _ _ bEntry _
  split at hPost; · exact Or.inl (supp_pure hPost)
  rename_i _ oEntry? _
  split at hPost; · exact Or.inl (supp_pure hPost)
  rcases supp_bind hPost with ⟨_, _, h1⟩
  split at h1; · exact Or.inl (supp_pure h1)
  rcases supp_bind h1 with ⟨_, _, h2⟩
  split at h2; · exact Or.inl (supp_pure h2)
  rcases supp_bind h2 with ⟨_, _, h3⟩
  split at h3; · exact Or.inl (supp_pure h3)
  have hAfterDh4 : ∀ (dh4 : Bytes) (ok : Bool)
      (h4 : res ∈ support (if (!ok) = true then pure (KeyIndResponse.noneResp, vs)
        else emitPrim (PrimQuery.kemDecaps bEntry.pqspkSk hdr.kemCt) >>= fun ss? =>
          match ss? with
          | none => pure (KeyIndResponse.noneResp, vs)
          | some ss => gdhAcceptFinishSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4 senderHonest)),
      res = (.noneResp, vs) ∨
      ∃ kEntry bEntry oEntry? ss dh4Check,
        res ∈ support (gdhAcceptFinishSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check senderHonest) := by
    intro dh4 ok h4
    cases ok with
    | false => exact Or.inl (supp_pure h4)
    | true =>
      rcases supp_bind h4 with ⟨ss?, _, h5⟩
      cases ss? with
      | none => exact Or.inl (supp_pure h5)
      | some ss => exact Or.inr ⟨kEntry, bEntry, oEntry?, ss, dh4, h5⟩
  cases isOpk with
  | false =>
    rcases supp_bind h3 with ⟨p, hp, h4⟩; rw [supp_pure hp] at h4; exact hAfterDh4 [] true h4
  | true =>
    cases opkMode with
    | true =>
      rcases supp_bind h3 with ⟨p, hp, h4⟩; rw [supp_pure hp] at h4; exact hAfterDh4 [] true h4
    | false =>
      rcases supp_bind h3 with ⟨d4, _, h3'⟩; rcases supp_bind h3' with ⟨p, hp, h4⟩
      rw [supp_pure hp] at h4; exact hAfterDh4 d4 (!decide (d4 = List.replicate 32 0)) h4

private theorem gdhHandleAcceptSpec_support_cases {opkMode : Bool} {S : Setup} {vs : GdhVMState S}
    {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    {hdr : HandshakeHdr} {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhHandleAcceptSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid hdr)) :
    res = (.noneResp, vs) ∨
    ∃ kEntry bEntry oEntry? ss dh4Check senderHonest,
      res ∈ support (gdhAcceptFinishSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check senderHonest) := by
  dsimp only [gdhHandleAcceptSpec] at hMem
  split at hMem; · exact Or.inl (supp_pure hMem)
  cases hU : decide ((k.val, j.val, thirdVal) ∈ if isOpk = true then vs.stA.st1.sim.base.usedRecvOPK else vs.stA.st1.sim.base.usedRecvNoOPK) with
  | true => rw [hU] at hMem; exact Or.inl (supp_pure hMem)
  | false =>
    rw [hU] at hMem
    rcases supp_bind hMem with ⟨hon?, _, hH⟩
    have hPost : ∃ senderOk, res ∈ support (gdhAcceptPostSenderSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid hdr hon?.isSome senderOk) := by
      cases hS : hon?.isSome with
      | true => rw [hS] at hH; rcases supp_bind hH with ⟨ok, hOk, hP⟩; rw [supp_pure hOk] at hP; exact ⟨true, hP⟩
      | false =>
        rw [hS] at hH; rcases supp_bind hH with ⟨_, _, hH1⟩; rcases supp_bind hH1 with ⟨ok, _, hP⟩
        exact ⟨ok, hP⟩
    rcases hPost with ⟨_, hP⟩
    rcases gdhAcceptPostSenderSpec_support_cases hP with rfl | ⟨kE, bE, oE, ss, d4, hF⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨kE, bE, oE, ss, d4, hon?.isSome, hF⟩

private theorem gdhHandleSimple_sameShadowAndResp {cfg : GdhCfg} {b : QueryBudget} {S : Setup}
    {vs : GdhVMState S} {gq : KeyIndQuery S} {res : KeyIndResponse × GdhVMState S}
    (hSimple : match gq with
      | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ | .roQuery _ => False
      | _ => True)
    (hMem : res ∈ support (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)) :
    SameShadowAndResp vs res.2 := by
  have mkEq : ∀ {vs' : GdhVMState S},
      (vs'.U = vs.U ∧ vs'.V = vs.V ∧ vs'.Up = vs.Up) →
      (vs'.advCands = vs.advCands ∧ vs'.stA.st1.sim.advRoLog = vs.stA.st1.sim.advRoLog) →
      (vs'.roCache = vs.roCache ∧ vs'.stA.st1.sim.rawRoCache = vs.stA.st1.sim.rawRoCache) →
      (vs'.stA.st1.sim.fgL = vs.stA.st1.sim.fgL ∧ vs'.fgSessL = vs.fgSessL) →
      vs'.stA.st1.sim.base.usedRecvOPK = vs.stA.st1.sim.base.usedRecvOPK →
      vs'.stA.st1.sim.base.usedRecvNoOPK = vs.stA.st1.sim.base.usedRecvNoOPK →
      vs'.stA.st1.sim.base.respSessions = vs.stA.st1.sim.base.respSessions →
      SameShadowAndResp vs vs' := fun h1 h2 h3 h4 hO hN hR => ⟨h1, h2, h3, h4, hO, hN, fun r hr => ⟨r, hR ▸ hr, rfl⟩⟩
  have hMapResp : ∀ f : SignalPqxdh.KeyIndRespEntry S → SignalPqxdh.KeyIndRespEntry S,
      (∀ x, (f x).sid = x.sid) →
      ∀ r ∈ vs.stA.st1.sim.base.respSessions.map f, ∃ r0 ∈ vs.stA.st1.sim.base.respSessions, r.sid = r0.sid := by
    intro f hf r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact ⟨x, hx, hf x⟩
  cases gq with
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | roQuery _ => exact False.elim hSimple
  | initPrin _ | genOPK _ _ _ | registerKey _ =>
    dsimp only [gdhHandleSpec, gdhHandleInitPrinSpec, gdhHandleGenOPKSpec, gdhHandleRegisterKeySpec] at hMem
    split at hMem
    · rw [supp_pure hMem]; exact sameShadowAndResp_refl vs
    · rcases supp_bind hMem with ⟨_, _, h1⟩; rcases supp_bind h1 with ⟨_, _, h2⟩
      rw [supp_pure h2]; exact mkEq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl
  | corruptIK _ | revealSpkSk _ _ =>
    dsimp only [gdhHandleSpec, gdhHandleCorruptIKSpec, gdhHandleRevealSpkSkSpec] at hMem
    split at hMem <;> (rw [supp_pure hMem]; exact mkEq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl)
  | genSPK _ _ =>
    dsimp only [gdhHandleSpec, gdhHandleGenSPKSpec] at hMem
    split at hMem; · rw [supp_pure hMem]; exact sameShadowAndResp_refl vs
    split at hMem; · rw [supp_pure hMem]; exact sameShadowAndResp_refl vs
    split at hMem; · rw [supp_pure hMem]; exact sameShadowAndResp_refl vs
    rcases supp_bind hMem with ⟨_, _, h1⟩; rcases supp_bind h1 with ⟨_, _, hI⟩
    split at hI
    · rcases supp_bind hI with ⟨_, _, h2⟩; rcases supp_bind h2 with ⟨_, _, h3⟩
      split at h3 <;> (rcases supp_bind h3 with ⟨_, _, h4⟩; rw [supp_pure h4]; exact mkEq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl)
    · rcases supp_bind hI with ⟨_, _, h2⟩; rcases supp_bind h2 with ⟨_, _, h3⟩; rcases supp_bind h3 with ⟨_, _, h4⟩
      split at h4 <;> (rcases supp_bind h4 with ⟨_, _, h5⟩; rcases supp_bind h5 with ⟨_, _, h6⟩; rw [supp_pure h6]; exact mkEq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl)
  | testSession _ =>
    dsimp only [gdhHandleSpec, gdhHandleTestSessSpec] at hMem
    split at hMem
    · split at hMem <;> (rw [supp_pure hMem]; exact mkEq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl)
    · split at hMem
      · split at hMem <;> rw [supp_pure hMem]
        · exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, hMapResp _ (fun x => by split <;> rfl)⟩⟩
        · exact sameShadowAndResp_refl vs
      · rw [supp_pure hMem]; exact sameShadowAndResp_refl vs
  | revealSessionKey _ =>
    dsimp only [gdhHandleSpec, gdhHandleRevealSessSpec] at hMem
    split at hMem
    · split at hMem <;> (rw [supp_pure hMem]; exact mkEq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl rfl)
    · split at hMem
      · split at hMem <;> rw [supp_pure hMem]
        · exact sameShadowAndResp_refl vs
        · exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, hMapResp _ (fun x => by split <;> rfl)⟩⟩
      · rw [supp_pure hMem]; exact sameShadowAndResp_refl vs
  | revealDhSecrets =>
    rw [supp_pure hMem]; exact sameShadowAndResp_refl vs

private theorem gdhRoQuery_support_cases {cfg : GdhCfg} {S : Setup} {vs : GdhVMState S}
    {secrets : Bytes} {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhHandleRoQuerySpec emitPrim emitDdh cfg vs secrets)) :
    let vs1 : GdhVMState S :=
      { vs with
        stA := { vs.stA with st1 := { vs.stA.st1 with sim := { vs.stA.st1.sim with advRoLog := secrets :: vs.stA.st1.sim.advRoLog } } }
        advCands := GdhEvalCoreHelpers.extractDhForMode (GdhProg.effMode cfg.mode) secrets :: vs.advCands }
    res.2 = vs1 ∨
    (parseRoSecrets secrets = none ∧ vs.roCache.find? (fun p => p.1 == secrets) = none ∧
      ∃ dk, res.2 = { vs1 with
        stA := { vs1.stA with st1 := { vs1.stA.st1 with sim := { vs1.stA.st1.sim with rawRoCache := (secrets, dk) :: vs1.stA.st1.sim.rawRoCache } } }
        roTree := vs.roTree.insert secrets (drKeyToFVal dk)
        roCache := (secrets, dk) :: vs.roCache }) ∨
    (∃ dh1 dh2 dh3 dh4? ss c1 c2 c3 pos4? dk,
      parseRoSecrets secrets = some (dh1, dh2, dh3, dh4?, ss) ∧
      vs.roCache.find? (fun p => p.1 == secrets) = none ∧
      c1 ∈ support (emitPrim (.isCanonical dh1)) ∧
      c2 ∈ support (emitPrim (.isCanonical dh2)) ∧
      c3 ∈ support (emitPrim (.isCanonical dh3)) ∧
      (match dh4? with | none => pos4? = none | some dh4 => ∃ c4 ∈ support (emitPrim (.isCanonical dh4)), pos4? = some (.secret dh4 c4)) ∧
      none ∈ support (fgFindMatchSpec emitDdh (.secret dh1 c1) (.secret dh2 c2) (.secret dh3 c3) pos4? ss vs.fgSessL) ∧
      res.2 = pushParsedRoState vs1 secrets (.secret dh1 c1) (.secret dh2 c2) (.secret dh3 c3) pos4? ss dk) := by
  intro vs1
  dsimp only [gdhHandleRoQuerySpec] at hMem
  cases hP : parseRoSecrets secrets with
  | none =>
    rw [hP] at hMem; cases hC : vs.roCache.find? (fun p => p.1 == secrets) with
    | some _ => rw [hC] at hMem; rw [supp_pure hMem]; exact Or.inl rfl
    | none =>
      rw [hC] at hMem; rcases supp_bind hMem with ⟨dk, _, h1⟩
      rw [supp_pure h1]; exact Or.inr (Or.inl ⟨rfl, rfl, dk, rfl⟩)
  | some t =>
    rcases t with ⟨dh1, dh2, dh3, dh4?, ss⟩; rw [hP] at hMem
    cases hC : vs.roCache.find? (fun p => p.1 == secrets) with
    | some _ => rw [hC] at hMem; rw [supp_pure hMem]; exact Or.inl rfl
    | none =>
      rw [hC] at hMem
      rcases supp_bind hMem with ⟨c1, hc1, h1⟩; rcases supp_bind h1 with ⟨c2, hc2, h2⟩
      rcases supp_bind h2 with ⟨c3, hc3, h3⟩
      cases dh4? with
      | none =>
        rcases supp_bind h3 with ⟨p, hp, h4⟩; rw [supp_pure hp] at h4
        rcases supp_bind h4 with ⟨hit?, hHit, hFin⟩
        cases hit? with
        | some _ => rw [supp_pure hFin]; exact Or.inl rfl
        | none =>
          rcases supp_bind hFin with ⟨dk, _, h5⟩; rw [supp_pure h5]
          exact Or.inr (Or.inr ⟨dh1, dh2, dh3, none, ss, c1, c2, c3, none, dk, rfl, rfl, hc1, hc2, hc3, rfl, hHit, rfl⟩)
      | some dh4 =>
        rcases supp_bind h3 with ⟨c4, hc4, h3'⟩; rcases supp_bind h3' with ⟨p, hp, h4⟩
        rw [supp_pure hp] at h4; rcases supp_bind h4 with ⟨hit?, hHit, hFin⟩
        cases hit? with
        | some _ => rw [supp_pure hFin]; exact Or.inl rfl
        | none =>
          rcases supp_bind hFin with ⟨dk, _, h5⟩; rw [supp_pure h5]
          exact Or.inr (Or.inr ⟨dh1, dh2, dh3, some dh4, ss, c1, c2, c3, some (.secret dh4 c4), dk, rfl, rfl, hc1, hc2, hc3, ⟨c4, hc4, rfl⟩, hHit, rfl⟩)

private theorem gdhInitFinishSpec_support_shape {S : Setup} {vs : GdhVMState S} {hasOpk : Bool}
    {sid : SessionId S} {pe : SignalPqxdh.PrincipalEntry} {bundle : PreKeyBundleInput}
    {ekASk ekAPk ss kemCt : Bytes} {isHonest fresh : Bool} {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhInitFinishSpec emitPrim emitDdh vs hasOpk sid pe bundle ekASk ekAPk ss kemCt isHonest fresh)) :
    ∃ (vs1 : GdhVMState S) (s : SignalPqxdh.KeyIndInitiatorEntry S),
      res.2 = pushInitSessState vs1 hasOpk s ∧
      (vs1 = vs ∨ ∃ pos1 pos2 pos3 pos4? dk0,
        none ∈ support (fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL) ∧
        vs1 = pushInitFgEntry vs ⟨pos1, pos2, pos3, pos4?, ss, dk0⟩) := by
  dsimp only [gdhInitFinishSpec] at hMem
  rcases supp_bind hMem with ⟨_, _, h1⟩; rcases supp_bind h1 with ⟨pos1, _, h2⟩
  rcases supp_bind h2 with ⟨pos2, _, h3⟩; rcases supp_bind h3 with ⟨pos3, _, h4⟩
  cases hO : bundle.opkB? with
  | none =>
    rw [hO] at h4; rcases supp_bind h4 with ⟨p, hp, h5⟩; rw [supp_pure hp] at h5
    rcases supp_bind h5 with ⟨hit?, hHitM, hHit⟩
    cases hit? with
    | some _ =>
      rcases supp_bind hHit with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
      rcases supp_bind hHit' with ⟨p?, _, hP⟩
      cases p? with
      | some _ => exact ⟨vs, _, supp_ite_pure_snd hP, Or.inl rfl⟩
      | none => rcases supp_bind hP with ⟨_, _, hF⟩; exact ⟨vs, _, supp_ite_pure_snd hF, Or.inl rfl⟩
    | none =>
      rcases supp_bind hHit with ⟨dk, _, hHit1⟩
      rcases supp_bind hHit1 with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
      rcases supp_bind hHit' with ⟨p?, _, hP⟩
      cases p? with
      | some _ => exact ⟨_, _, supp_ite_pure_snd hP, Or.inr ⟨pos1, pos2, pos3, none, dk, hHitM, rfl⟩⟩
      | none => rcases supp_bind hP with ⟨_, _, hF⟩; exact ⟨_, _, supp_ite_pure_snd hF, Or.inr ⟨pos1, pos2, pos3, none, dk, hHitM, rfl⟩⟩
  | some _ =>
    rw [hO] at h4; rcases supp_bind h4 with ⟨p4, _, h4'⟩; rcases supp_bind h4' with ⟨p, hp, h5⟩; rw [supp_pure hp] at h5
    rcases supp_bind h5 with ⟨hit?, hHitM, hHit⟩
    cases hit? with
    | some _ =>
      rcases supp_bind hHit with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
      rcases supp_bind hHit' with ⟨p?, _, hP⟩
      cases p? with
      | some _ => exact ⟨vs, _, supp_ite_pure_snd hP, Or.inl rfl⟩
      | none => rcases supp_bind hP with ⟨_, _, hF⟩; exact ⟨vs, _, supp_ite_pure_snd hF, Or.inl rfl⟩
    | none =>
      rcases supp_bind hHit with ⟨dk, _, hHit1⟩
      rcases supp_bind hHit1 with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
      rcases supp_bind hHit' with ⟨p?, _, hP⟩
      cases p? with
      | some _ => exact ⟨_, _, supp_ite_pure_snd hP, Or.inr ⟨pos1, pos2, pos3, some p4, dk, hHitM, rfl⟩⟩
      | none => rcases supp_bind hP with ⟨_, _, hF⟩; exact ⟨_, _, supp_ite_pure_snd hF, Or.inr ⟨pos1, pos2, pos3, some p4, dk, hHitM, rfl⟩⟩

private theorem gdhAcceptFinishSpec_support_shape {opkMode : Bool} {S : Setup} {vs : GdhVMState S}
    {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    {kEntry : SignalPqxdh.PrincipalEntry} {bEntry : SignalPqxdh.SpkBundleEntry}
    {oEntry? : Option OpkEntry} {hdr : HandshakeHdr} {ss dh4Check : Bytes} {senderHonest : Bool}
    {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhAcceptFinishSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check senderHonest)) :
    ∃ (e? : Option FgPatchEntry) (rE : SignalPqxdh.KeyIndRespEntry S),
      rE.sid = sid ∧
      res.2 = pushAcceptRespState (applyOptFgEntry vs e?) isOpk k j thirdVal hdr rE ∧
      (e? = none ∨ ∃ pos1 pos2 pos3 pos4? dk0,
        none ∈ support (fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss vs.stA.st1.sim.fgL) ∧
        e? = some ⟨pos1, pos2, pos3, pos4?, ss, dk0⟩) := by
  dsimp only [gdhAcceptFinishSpec] at hMem
  rcases supp_bind hMem with ⟨pos1, _, h1⟩; rcases supp_bind h1 with ⟨pos2, _, h2⟩
  rcases supp_bind h2 with ⟨pos3, _, h3⟩
  cases isOpk with
  | false =>
    rcases supp_bind h3 with ⟨p, hp, h4⟩; rw [supp_pure hp] at h4
    rcases supp_bind h4 with ⟨hit?, hHitM, hHit⟩
    cases hit? with
    | some _ =>
      rcases supp_bind hHit with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
      rcases supp_bind hHit' with ⟨p?, _, hP⟩
      cases p? <;> (rcases supp_bind hP with ⟨_, _, hF⟩; rw [supp_pure hF]; exact ⟨none, _, rfl, rfl, Or.inl rfl⟩)
    | none =>
      rcases supp_bind hHit with ⟨dk, _, hHit1⟩
      rcases supp_bind hHit1 with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
      rcases supp_bind hHit' with ⟨p?, _, hP⟩
      cases p? <;> (rcases supp_bind hP with ⟨_, _, hF⟩; rw [supp_pure hF]; exact ⟨_, _, rfl, rfl, Or.inr ⟨pos1, pos2, pos3, none, dk, hHitM, rfl⟩⟩)
  | true =>
    cases opkMode with
    | true =>
      rcases supp_bind h3 with ⟨p4, _, h3'⟩; rcases supp_bind h3' with ⟨p, hp, h4⟩; rw [supp_pure hp] at h4
      rcases supp_bind h4 with ⟨hit?, hHitM, hHit⟩
      cases hit? with
      | some _ =>
        rcases supp_bind hHit with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
        rcases supp_bind hHit' with ⟨p?, _, hP⟩
        cases p? <;> (rcases supp_bind hP with ⟨_, _, hF⟩; rw [supp_pure hF]; exact ⟨none, _, rfl, rfl, Or.inl rfl⟩)
      | none =>
        rcases supp_bind hHit with ⟨dk, _, hHit1⟩
        rcases supp_bind hHit1 with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
        rcases supp_bind hHit' with ⟨p?, _, hP⟩
        cases p? <;> (rcases supp_bind hP with ⟨_, _, hF⟩; rw [supp_pure hF]; exact ⟨_, _, rfl, rfl, Or.inr ⟨pos1, pos2, pos3, some p4, dk, hHitM, rfl⟩⟩)
    | false =>
      rcases supp_bind h3 with ⟨c4, _, h3'⟩; rcases supp_bind h3' with ⟨p, hp, h4⟩; rw [supp_pure hp] at h4
      rcases supp_bind h4 with ⟨hit?, hHitM, hHit⟩
      cases hit? with
      | some _ =>
        rcases supp_bind hHit with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
        rcases supp_bind hHit' with ⟨p?, _, hP⟩
        cases p? <;> (rcases supp_bind hP with ⟨_, _, hF⟩; rw [supp_pure hF]; exact ⟨none, _, rfl, rfl, Or.inl rfl⟩)
      | none =>
        rcases supp_bind hHit with ⟨dk, _, hHit1⟩
        rcases supp_bind hHit1 with ⟨x, hx, hHit'⟩; rw [supp_pure hx] at hHit'
        rcases supp_bind hHit' with ⟨p?, _, hP⟩
        cases p? <;> (rcases supp_bind hP with ⟨_, _, hF⟩; rw [supp_pure hF]; exact ⟨_, _, rfl, rfl, Or.inr ⟨pos1, pos2, pos3, some (.secret dh4Check c4), dk, hHitM, rfl⟩⟩)

private theorem gdhAcceptFinishSpec_respUsedInv {opkMode : Bool} {S : Setup} {vs : GdhVMState S}
    {isOpk : Bool} {k : Fin S.N_id} {j : Fin S.N_recv} {thirdVal : Nat} {sid : SessionId S}
    {kEntry : SignalPqxdh.PrincipalEntry} {bEntry : SignalPqxdh.SpkBundleEntry}
    {oEntry? : Option OpkEntry} {hdr : HandshakeHdr} {ss dh4Check : Bytes} {senderHonest : Bool}
    (hSidInfo : (isOpk = true → ∃ o : Fin S.N_opk, thirdVal = o.val ∧ sid = .recvOPK k j o) ∧
      (isOpk = false → ∃ l : Fin S.N_no_opk, thirdVal = l.val ∧ sid = .recvNoOPK k j l))
    (hRU : GdhRespUsedInv vs) {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhAcceptFinishSpec emitPrim emitDdh opkMode vs isOpk k j thirdVal sid kEntry bEntry oEntry? hdr ss dh4Check senderHonest)) :
    GdhRespUsedInv res.2 := by
  rcases gdhAcceptFinishSpec_support_shape hMem with ⟨e?, rE, hSidR, hEq, _⟩; rw [hEq]
  have h1 : GdhRespUsedInv (applyOptFgEntry vs e?) := by cases e? <;> exact hRU
  intro r hr; dsimp only [pushAcceptRespState] at hr ⊢
  cases hr with
  | head =>
    cases isOpk with
    | true =>
      rcases hSidInfo.1 rfl with ⟨o, hO, hSid⟩
      exact ⟨(fun k' j' o' hE => by rw [hSidR, hSid, SessionId.recvOPK.injEq] at hE; rcases hE with ⟨rfl, rfl, rfl⟩; simp only [↓reduceIte, hO, List.mem_cons, true_or]),
        (fun k' j' l' hE => by rw [hSidR, hSid] at hE; cases hE)⟩
    | false =>
      rcases hSidInfo.2 rfl with ⟨l, hL, hSid⟩
      exact ⟨(fun k' j' o' hE => by rw [hSidR, hSid] at hE; cases hE),
        (fun k' j' l' hE => by rw [hSidR, hSid, SessionId.recvNoOPK.injEq] at hE; rcases hE with ⟨rfl, rfl, rfl⟩; simp only [Bool.false_eq_true, ↓reduceIte, hL, List.mem_cons, true_or])⟩
  | tail _ hIn =>
    have hPrev := h1 r hIn
    cases isOpk with
    | true => simp only [↓reduceIte]; exact ⟨fun k' j' o' hE => List.mem_cons_of_mem _ (hPrev.1 k' j' o' hE), hPrev.2⟩
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hPrev.1, fun k' j' l' hE => List.mem_cons_of_mem _ (hPrev.2 k' j' l' hE)⟩

/-- `gdhHandleSpec` preserves `GdhRespUsedInv` across all 14 `KeyIndQuery` arms. -/
theorem gdhHandleSpec_preserves_respUsedInv (cfg : GdhCfg) (b : QueryBudget) {S : Setup}
    {vs : GdhVMState S} (hRU : GdhRespUsedInv vs) (gq : KeyIndQuery S)
    {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)) :
    GdhRespUsedInv res.2 := by
  cases gq with
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
    dsimp only [gdhHandleSpec] at hMem
    rcases gdhHandleInitiateSpec_support_cases hMem with rfl | ⟨_, _, _, _, _, _, _, hFin⟩
    · exact hRU
    · rcases gdhInitFinishSpec_support_shape hFin with ⟨vs1, _, hEq, h1⟩
      rcases h1 with rfl | ⟨_, _, _, _, _, _, rfl⟩ <;> (rw [hEq]; exact hRU)
  | acceptOPK k j o hdr =>
    dsimp only [gdhHandleSpec] at hMem
    rcases gdhHandleAcceptSpec_support_cases hMem with rfl | ⟨_, _, _, _, _, _, hFin⟩
    · exact hRU
    · exact gdhAcceptFinishSpec_respUsedInv ⟨fun _ => ⟨o, rfl, rfl⟩, fun h => by cases h⟩ hRU hFin
  | acceptNoOPK k j l hdr =>
    dsimp only [gdhHandleSpec] at hMem
    rcases gdhHandleAcceptSpec_support_cases hMem with rfl | ⟨_, _, _, _, _, _, hFin⟩
    · exact hRU
    · exact gdhAcceptFinishSpec_respUsedInv ⟨(fun h => by cases h), fun _ => ⟨l, rfl, rfl⟩⟩ hRU hFin
  | roQuery secrets =>
    dsimp only [gdhHandleSpec] at hMem
    rcases gdhRoQuery_support_cases hMem with hEq | ⟨_, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ <;> (rw [hEq]; exact hRU)
  | _ => exact sameShadowAndResp_respUsed (gdhHandleSimple_sameShadowAndResp trivial hMem) hRU

private theorem guardDdhSpec_support_eq {d : Bytes → Bytes → Bytes → Bool}
    (hDdh : ∀ X Y Z b, b ∈ support (emitDdh (X, Y, Z)) → b = d X Y Z)
    {X Y Z : Bytes} {b : Bool} (hb : b ∈ support (guardDdhSpec emitDdh X Y Z)) :
    b = guardedDdh d X Y Z := by
  dsimp only [guardDdhSpec, guardedDdh] at hb ⊢
  split at hb
  · rename_i hLen; simp only [hLen]; exact hDdh X Y Z b hb
  · rename_i hLen; simp only [hLen, ↓reduceIte]; simp only [mem_support_pure_iff] at hb; exact hb

private theorem ddhEqSpec_support_eq {d : Bytes → Bytes → Bytes → Bool}
    (hDdh : ∀ X Y Z b, b ∈ support (emitDdh (X, Y, Z)) → b = d X Y Z)
    {p1 p2 : FgPoS} {b : Bool} (hb : b ∈ support (ddhEqSpec emitDdh p1 p2)) :
    b = ddhEqPure (guardedDdh d) p1 p2 := by
  cases p1 <;> cases p2 <;> dsimp only [ddhEqSpec, ddhEqPure] at hb ⊢
  · simp only [mem_support_pure_iff] at hb; exact hb
  · split at hb
    · rename_i hc; simp only [hc]; exact guardDdhSpec_support_eq hDdh hb
    · rename_i hc; simp only [hc]; simp only [mem_support_pure_iff] at hb; exact hb
  · split at hb
    · rename_i hc; simp only [hc]; exact guardDdhSpec_support_eq hDdh hb
    · rename_i hc; simp only [hc]; simp only [mem_support_pure_iff] at hb; exact hb
  · simp only [mem_support_pure_iff] at hb; exact hb

private theorem fgEntryMatchesSpec_support_eq {d : Bytes → Bytes → Bytes → Bool}
    (hDdh : ∀ X Y Z b, b ∈ support (emitDdh (X, Y, Z)) → b = d X Y Z)
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes} {e : FgPatchEntry} {b : Bool}
    (hb : b ∈ support (fgEntryMatchesSpec emitDdh pos1 pos2 pos3 pos4? ss e)) :
    b = fgEntryMatchesPure (guardedDdh d) pos1 pos2 pos3 pos4? ss e := by
  cases e with | mk ep1 ep2 ep3 ep4? ess edk =>
  dsimp only [fgEntryMatchesSpec, fgEntryMatchesPure] at hb ⊢
  cases hSs : (ss == ess) with
  | false => simp only [bne, hSs, Bool.not_false, ↓reduceIte, Bool.false_and, mem_support_pure_iff] at hb ⊢; exact hb
  | true =>
    simp only [bne, hSs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and, mem_support_bind_iff] at hb ⊢
    rcases hb with ⟨b1, hb1, b2, hb2, b3, hb3, b4, hb4, hP⟩
    rw [ddhEqSpec_support_eq hDdh hb1, ddhEqSpec_support_eq hDdh hb2, ddhEqSpec_support_eq hDdh hb3] at hP
    have hb4' : b4 = ddhEqOptPure (guardedDdh d) pos4? ep4? := by
      cases pos4? <;> cases ep4? <;> dsimp only [ddhEqOptSpec, ddhEqOptPure] at hb4 ⊢
      · simp only [mem_support_pure_iff] at hb4; exact hb4
      · simp only [mem_support_pure_iff] at hb4; exact hb4
      · simp only [mem_support_pure_iff] at hb4; exact hb4
      · exact ddhEqSpec_support_eq hDdh hb4
    rw [hb4', mem_support_pure_iff] at hP; exact hP

private theorem fgFindMatchSpec_support_eq {d : Bytes → Bytes → Bytes → Bool}
    (hDdh : ∀ X Y Z b, b ∈ support (emitDdh (X, Y, Z)) → b = d X Y Z)
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS} {ss : Bytes} :
    ∀ {L : List FgPatchEntry} {r : Option DRKey},
      r ∈ support (fgFindMatchSpec emitDdh pos1 pos2 pos3 pos4? ss L) →
      r = fgFindMatchPure (guardedDdh d) pos1 pos2 pos3 pos4? ss L
  | [], _, hr => by simp only [fgFindMatchSpec, fgFindMatchPure, mem_support_pure_iff] at hr ⊢; exact hr
  | e :: rest, r, hr => by
    dsimp only [fgFindMatchSpec, fgFindMatchPure] at hr ⊢; simp only [mem_support_bind_iff] at hr
    rcases hr with ⟨m, hm, hr⟩; rw [fgEntryMatchesSpec_support_eq hDdh hm] at hr
    cases hEq : fgEntryMatchesPure (guardedDdh d) pos1 pos2 pos3 pos4? ss e
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hr ⊢; exact fgFindMatchSpec_support_eq hDdh hr
    · simp only [hEq, ↓reduceIte, mem_support_pure_iff] at hr ⊢; exact hr

/-- `gdhHandleSpec` preserves `GdhSimRel` across all 14 `KeyIndQuery` arms whenever `emitPrim`
agrees with `isCanon` on `.isCanonical` and `emitDdh` agrees with `d`. -/
theorem gdhHandleSpec_preserves_simRel
    {isCanon : Bytes → Bool} {d : Bytes → Bytes → Bytes → Bool} {U_in V_in : Bytes}
    (hCanon : ∀ bs b, b ∈ support (emitPrim (.isCanonical bs)) → b = isCanon bs)
    (hDdh : ∀ X Y Z b, b ∈ support (emitDdh (X, Y, Z)) → b = d X Y Z)
    (cfg : GdhCfg) (b : QueryBudget) {S : Setup} {vs : GdhVMState S}
    (hRel : GdhSimRel cfg isCanon (guardedDdh d) U_in V_in vs)
    (gq : KeyIndQuery S) {res : KeyIndResponse × GdhVMState S}
    (hMem : res ∈ support (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)) :
    GdhSimRel cfg isCanon (guardedDdh d) U_in V_in res.2 := by
  cases gq with
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ =>
    dsimp only [gdhHandleSpec] at hMem
    rcases gdhHandleInitiateSpec_support_cases hMem with rfl | ⟨_, _, _, _, _, _, _, hFin⟩; · exact hRel
    rcases gdhInitFinishSpec_support_shape hFin with ⟨vs1, _, hEq, h1⟩; rw [hEq]
    have hRel1 : GdhSimRel cfg isCanon (guardedDdh d) U_in V_in vs1 := by
      rcases h1 with rfl | ⟨p1, p2, p3, p4?, dk0, hHitM, rfl⟩; · exact hRel
      exact gdhSimRel_insertSess hRel (e := ⟨p1, p2, p3, p4?, _, dk0⟩) (fgFindMatchSpec_support_eq hDdh hHitM).symm ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact gdhSimRel_sameShadow hRel1 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ =>
    dsimp only [gdhHandleSpec] at hMem
    rcases gdhHandleAcceptSpec_support_cases hMem with rfl | ⟨_, _, _, _, _, _, hFin⟩; · exact hRel
    rcases gdhAcceptFinishSpec_support_shape hFin with ⟨e?, _, _, hEq, h1⟩; rw [hEq]
    have hRel1 : GdhSimRel cfg isCanon (guardedDdh d) U_in V_in (applyOptFgEntry vs e?) := by
      rcases h1 with rfl | ⟨p1, p2, p3, p4?, dk0, hHitM, rfl⟩; · exact hRel
      exact gdhSimRel_insertSess hRel (e := ⟨p1, p2, p3, p4?, _, dk0⟩) (fgFindMatchSpec_support_eq hDdh hHitM).symm ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact gdhSimRel_sameShadow hRel1 ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | roQuery secrets =>
    dsimp only [gdhHandleSpec] at hMem
    rcases gdhRoQuery_support_cases hMem with hEq | ⟨hP, hC, dk, hEq⟩ |
      ⟨dh1, dh2, dh3, dh4?, ss, c1, c2, c3, pos4?, dk, hP, hC, hc1, hc2, hc3, hP4, hHit, hEq⟩
    · rw [hEq]; exact gdhSimRel_pushAdvCands hRel ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    · rw [hEq]; exact gdhSimRel_insertUnparsed hRel hP hC ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    · rw [hCanon dh1 c1 hc1, hCanon dh2 c2 hc2, hCanon dh3 c3 hc3] at hHit hEq
      have hPos4Eq : pos4? = dh4?.map (fun dh4 => FgPoS.secret dh4 (isCanon dh4)) := by
        cases dh4? with | none => exact hP4 | some dh4 => rcases hP4 with ⟨c4, hc4, rfl⟩; rw [hCanon dh4 c4 hc4]; rfl
      subst hPos4Eq; rw [hEq]
      exact gdhSimRel_insertParsed hRel
        (e := ⟨.secret dh1 (isCanon dh1), .secret dh2 (isCanon dh2), .secret dh3 (isCanon dh3), dh4?.map (fun dh4 => FgPoS.secret dh4 (isCanon dh4)), ss, dk⟩)
        ⟨dh1, dh2, dh3, dh4?, ss, hP, rfl, rfl, rfl, rfl, rfl⟩ hC (fgFindMatchSpec_support_eq hDdh hHit).symm
        ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | _ =>
    have hS := gdhHandleSimple_sameShadowAndResp trivial hMem
    exact gdhSimRel_sameShadow hRel hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1

end SupportInvs

section EvalHandle

variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

private inductive PureStepKind
  | seq (s1 s2 : FStmt)
  | ifTrue (v : FVar) (sT sE : FStmt)
  | other

private def classifyStmt : FStmt → PureStepKind
  | .seq s1 s2 => .seq s1 s2
  | .ifTrue v sT sE => .ifTrue v sT sE
  | _ => .other

private theorem classifyStmt_seq {s s1 s2 : FStmt} (h : classifyStmt s = .seq s1 s2) : s = .seq s1 s2 := by
  cases s <;> cases h; rfl

private theorem classifyStmt_ifTrue {s sT sE : FStmt} {v : FVar} (h : classifyStmt s = .ifTrue v sT sE) :
    s = .ifTrue v sT sE := by
  cases s <;> cases h; rfl

private def evalPureUntil : Nat → FStmt → FEnv → FCost → Option (FStmt × FEnv × FCost)
  | 0, s, env, acc => some (s, env, acc)
  | n + 1, s, env, acc =>
    match classifyStmt s with
    | .seq s1 s2 =>
      match evalPureAtom s1 env with
      | some (env', c1) => evalPureUntil n s2 env' (acc + c1)
      | none => some (s, env, acc)
    | .ifTrue v sT sE =>
      match env v with
      | .bool true => evalPureUntil n sT env (acc + { steps := 1 })
      | .bool false => evalPureUntil n sE env (acc + { steps := 1 })
      | _ => none
    | .other => some (s, env, acc)

private theorem peel_until {p : FProg} {fuel : Nat} :
    ∀ {n : Nat} {s sRest : FStmt} {env env' : FEnv} {acc cPre : FCost}
      {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop},
    evalPureUntil n s env acc = some (sRest, env', cPre) →
    EvalOk oracleSem p fuel sRest env' comp (fun a e c => post a e (cPre + c)) →
    EvalOk oracleSem p fuel s env comp (fun a e c => post a e (acc + c)) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ hU hRest; cases hU; exact hRest
  | succ n ih =>
    intro s sRest env env' acc cPre α comp post hU hRest
    dsimp only [evalPureUntil] at hU
    cases hK : classifyStmt s with
    | other => rw [hK] at hU; cases hU; exact hRest
    | seq s1 s2 =>
      rw [hK] at hU; dsimp only at hU; rw [classifyStmt_seq hK]
      cases hA : evalPureAtom s1 env with
      | none => rw [hA] at hU; cases hU; rw [← classifyStmt_seq hK]; exact hRest
      | some ec =>
        rcases ec with ⟨e1, c1⟩; rw [hA] at hU
        exact evalOk_seq_pureStmt (evalFStmt_of_evalPureAtom fuel hA)
          ((ih hU hRest).conseq rfl (fun _ _ _ h => by simpa only [FCost.add_assoc] using h))
    | ifTrue v sT sE =>
      rw [hK] at hU; dsimp only at hU; rw [classifyStmt_ifTrue hK]
      cases hv : env v with
      | bool b =>
        cases b with
        | true =>
          rw [hv] at hU
          exact EvalOk.ifTrue_true hv ((ih hU hRest).conseq rfl (fun _ _ _ h => by simpa only [FCost.add_assoc] using h))
        | false =>
          rw [hv] at hU
          exact EvalOk.ifTrue_false hv ((ih hU hRest).conseq rfl (fun _ _ _ h => by simpa only [FCost.add_assoc] using h))
      | _ => rw [hv] at hU; cases hU

private theorem peel_until_zero {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env env' : FEnv}
    {cPre : FCost} {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hU : evalPureUntil n s env {} = some (sRest, env', cPre))
    (hRest : EvalOk oracleSem p fuel sRest env' comp (fun a e c => post a e (cPre + c))) :
    EvalOk oracleSem p fuel s env comp post :=
  (peel_until hU hRest).conseq rfl (fun _ _ _ h => by simpa only [FCost.add_zero_left] using h)

private theorem evalOk_conseq_support {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post post' : α → FEnv → FCost → Prop}
    (h : EvalOk oracleSem p fuel s env comp post)
    (hp : ∀ a e c, a ∈ support comp → post a e c → post' a e c) :
    EvalOk oracleSem p fuel s env comp post' := by
  rcases h with ⟨m, h1, h2, h3⟩
  refine ⟨m, h1, fun t ht => hp t.1 t.2.1 t.2.2 ?_ (h2 t ht), h3⟩
  rw [← h1, map_eq_bind_pure_comp, mem_support_bind_iff]
  exact ⟨t, ht, by simp only [Function.comp, mem_support_pure_iff]⟩

private abbrev OnBodyCost (c : FCost) (cS cB cH mOn mOff maxB : Nat) : Prop :=
  CostLe c (4 * mOff + 21 * mOn + 16)
    ((23 * mOn + 19) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 440 * mOn + 1400)
    ((23 * mOn + 19) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 16 * mOn * maxB + 6 * maxB + 224)
    ((23 * mOn + 19) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 430 * mOn + 2 * maxB + 1500)

private abbrev HandleCorePost (emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q))
    (emitSig : (q : SigQuery) → OracleComp (unifSpec + W) Bytes)
    {S : Setup} (cS cB cH mOn mOff : Nat) (vs : GdhVMState S) (gq : KeyIndQuery S)
    (res : KeyIndResponse × GdhVMState S) (e' : FEnv) (c : FCost) : Prop :=
  let mOn' := if isRoQuery gq then mOn else mOn + 1
  let mOff' := if isRoQuery gq then mOff + 1 else mOff
  e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
  GdhVMStructInv S mOn' mOff' res.2 ∧ GdhRespUsedInv res.2 ∧
  c.q ≤ (if isRoQuery gq then 4 * mOn + 4 else 4 * mOff + 21 * mOn + 16) ∧
  (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig →
    GdhVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
    GdhVMInv S mOn' mOff' maxB res.2 ∧ respBytesLe maxB res.1 ∧
    let mc := gdhHandleMaxCost cS cB cH mOn mOff maxB gq
    CostLe c mc.q mc.steps mc.bulk mc.heap)

private theorem costLe_of_eq {c1 c2 : FCost} {q s b h : Nat}
    (heq : c2 = c1) (hc : CostLe c1 q s b h) : CostLe c2 q s b h := heq ▸ hc

private theorem costLe_add_overhead_on {cOver cHnd : FCost} {mOn mOff maxB cS cB cH : Nat}
    (hO : CostLe cOver 0 36 0 36) (hH : OnBodyCost cHnd cS cB cH mOn mOff maxB) :
    let mc := gdhOnMaxCost cS cB cH mOn mOff maxB
    CostLe (cOver + cHnd) mc.q mc.steps mc.bulk mc.heap :=
  (hO.add hH).poly_mono
    [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 0 + (4 * nv 1 + 21 * nv 0 + 16)) (q2 := 4 * nv 1 + 21 * nv 0 + 16)
    (s1 := 36 + ((23 * nv 0 + 19) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 440 * nv 0 + 1400))
    (s2 := (23 * nv 0 + 19) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 440 * nv 0 + 1440)
    (b1 := 0 + ((23 * nv 0 + 19) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 16 * nv 0 * nv 2 + 6 * nv 2 + 224))
    (b2 := (23 * nv 0 + 19) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 16 * nv 0 * nv 2 + 6 * nv 2 + 240)
    (h1 := 36 + ((23 * nv 0 + 19) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 430 * nv 0 + 2 * nv 2 + 1500))
    (h2 := (23 * nv 0 + 19) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 430 * nv 0 + 2 * nv 2 + 1540)

private theorem costLe_small_on {c : FCost} {mOn mOff maxB cS cB cH kP kS kB kH q0 s0 b0 h0 bM hM : Nat}
    (hMaxB : 1 ≤ maxB)
    (hc : CostLe c q0 (kP * primUnitStep (cS + 2) maxB + kS * mOn + s0)
      (kP * primUnitBulk cB maxB + kB * mOn + bM * maxB + b0)
      (kP * primUnitHeap (cH + 3) maxB + kH * mOn + hM * maxB + h0))
    (hq : q0 ≤ 16) (hkP : kP ≤ 19) (hkS : kS ≤ 440) (hs0 : s0 ≤ 1400) (hkB : kB ≤ 16) (hbM : bM ≤ 6) (hb0 : b0 ≤ 224)
    (hkH : kH ≤ 430) (hhM : hM ≤ 2) (hh0 : h0 ≤ 1500) : OnBodyCost c cS cB cH mOn mOff maxB := by
  have hkP' : kP ≤ 23 * mOn + 19 := Nat.le_trans hkP (Nat.le_add_left 19 _)
  have hBM : kB * mOn ≤ 16 * mOn * maxB := Nat.le_trans (Nat.mul_le_mul_right mOn hkB) (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (16 * mOn) hMaxB)
  refine hc.mono (Nat.le_trans hq (Nat.le_add_left 16 _))
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hkP') (Nat.mul_le_mul_right mOn hkS)) hs0) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _))
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hkP') hBM) (Nat.mul_le_mul_right maxB hbM)) hb0) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) _))
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hkP') (Nat.mul_le_mul_right mOn hkH)) (Nat.mul_le_mul_right maxB hhM)) hh0) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) _))

private theorem costLe_accept_to_on {c : FCost} {mOn mOff maxB cS cB cH : Nat}
    (hc : CostLe c (4 * mOff + 14 * mOn + 14)
      ((10 * mOn + 14) * primUnitStep (cS + 2) maxB + (mOff + mOn) * (6960 * cS + 300) + 245 * mOn + 880)
      ((10 * mOn + 14) * primUnitBulk cB maxB + (mOff + mOn) * (6960 * cB + 18 * maxB) + 11 * mOn * maxB + 224)
      ((10 * mOn + 14) * primUnitHeap (cH + 3) maxB + (mOff + mOn) * (6960 * cH + 324) + 260 * mOn + 950)) :
    OnBodyCost c cS cB cH mOn mOff maxB :=
  hc.poly_mono
    [mOn, mOff, maxB, cS, cB, cH, primUnitStep (cS + 2) maxB, primUnitBulk cB maxB, primUnitHeap (cH + 3) maxB]
    (q1 := 4 * nv 1 + 14 * nv 0 + 14) (q2 := 4 * nv 1 + 21 * nv 0 + 16)
    (s1 := (10 * nv 0 + 14) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 245 * nv 0 + 880)
    (s2 := (23 * nv 0 + 19) * nv 6 + (nv 1 + nv 0) * (6960 * nv 3 + 300) + 440 * nv 0 + 1400)
    (b1 := (10 * nv 0 + 14) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 11 * nv 0 * nv 2 + 224)
    (b2 := (23 * nv 0 + 19) * nv 7 + (nv 1 + nv 0) * (6960 * nv 4 + 18 * nv 2) + 16 * nv 0 * nv 2 + 6 * nv 2 + 224)
    (h1 := (10 * nv 0 + 14) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 260 * nv 0 + 950)
    (h2 := (23 * nv 0 + 19) * nv 8 + (nv 1 + nv 0) * (6960 * nv 5 + 324) + 430 * nv 0 + 2 * nv 2 + 1500)

private theorem call_handler_on {cfg : GdhCfg} {S : Setup} {b : QueryBudget}
    {mOn mOff f0 fnId : Nat} {args : List FVar} {env : FEnv} {fn : FFunc}
    {vs : GdhVMState S} {gq : KeyIndQuery S} {cOver : FCost}
    (hRo : isRoQuery gq = false) (hOver : CostLe (cOver + { steps := args.length + 2 }) 0 36 0 36)
    (hfn : (gdhFProg cfg S b)[fnId]? = some fn) (harity : args.length = fn.arity) (hRU : GdhRespUsedInv vs)
    (hBody : EvalOk oracleSem (gdhFProg cfg S b) f0 fn.body (mkCalleeEnv (args.map env))
      (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)
      (fun res e0 c0 => e0 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S (mOn + 1) mOff res.2 ∧ c0.q ≤ 4 * mOff + 21 * mOn + 16 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig → GdhVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
          GdhVMInv S (mOn + 1) mOff maxB res.2 ∧ respBytesLe maxB res.1 ∧ OnBodyCost c0 cS cB cH mOn mOff maxB))) :
    EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1) (.call 0 fnId args) env (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)
      (fun res e' c => HandleCorePost emitPrim emitSig cS cB cH mOn mOff vs gq res e' (cOver + c)) := by
  refine EvalOk.call hfn harity (evalOk_conseq_support hBody ?_)
  intro res e0 c0 hSup hB
  simp only [HandleCorePost, hRo, Bool.false_eq_true, ↓reduceIte, Function.update_apply, gdhHandleMaxCost]
  have hqTot : (cOver + ({ steps := args.length + 2 } + c0)).q ≤ 4 * mOff + 21 * mOn + 16 := by
    rw [← FCost.add_assoc, fcost_add_q, Nat.eq_zero_of_le_zero hOver.1, Nat.zero_add]; exact hB.2.2.1
  refine ⟨hB.1, hB.2.1, gdhHandleSpec_preserves_respUsedInv cfg b hRU gq hSup, hqTot, fun hES hESS hInv hQ => ?_⟩
  have hR := hB.2.2.2 hES hESS hInv hQ
  exact ⟨hR.1, hR.2.1, costLe_of_eq (FCost.add_assoc _ _ _).symm (costLe_add_overhead_on hOver hR.2.2)⟩

private theorem call_zeroq_on {cfg : GdhCfg} {S : Setup} {b : QueryBudget}
    {mOn mOff f0 fnId kS kB kH s0 b0 h0 : Nat} {args : List FVar} {env : FEnv} {fn : FFunc}
    {vs : GdhVMState S} {gq : KeyIndQuery S} {cOver : FCost}
    (hRo : isRoQuery gq = false) (hOver : CostLe (cOver + { steps := args.length + 2 }) 0 36 0 36)
    (hfn : (gdhFProg cfg S b)[fnId]? = some fn) (harity : args.length = fn.arity) (hRU : GdhRespUsedInv vs)
    (hBody : EvalOk oracleSem (gdhFProg cfg S b) f0 fn.body (mkCalleeEnv (args.map env))
      (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)
      (fun res e0 c0 => e0 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn mOff res.2 ∧ c0.q = 0 ∧
        (∀ {maxB : Nat}, GdhVMInv S mOn mOff maxB vs → GdhVMInv S mOn mOff maxB res.2 ∧ respBytesLe maxB res.1) ∧
        CostLe c0 0 (kS * mOn + s0) (kB * mOn + b0) (kH * mOn + h0)))
    (hkS : kS ≤ 440 := by decide) (hs0 : s0 ≤ 1400 := by decide) (hkB : kB ≤ 16 := by decide)
    (hb0 : b0 ≤ 224 := by decide) (hkH : kH ≤ 430 := by decide) (hh0 : h0 ≤ 1500 := by decide) :
    EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1) (.call 0 fnId args) env (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)
      (fun res e' c => HandleCorePost emitPrim emitSig cS cB cH mOn mOff vs gq res e' (cOver + c)) := by
  refine call_handler_on (S := S) (b := b) (gq := gq) hRo hOver hfn harity hRU (hBody.conseq rfl ?_)
  intro res e0 c0 hB
  refine ⟨hB.1, hB.2.1.mono (Nat.le_succ _) (Nat.le_refl _), by rw [hB.2.2.1]; exact Nat.zero_le _, fun _ _ hInv _ => ?_⟩
  have hR := hB.2.2.2.1 hInv
  exact ⟨hR.1.mono (Nat.le_succ _) (Nat.le_refl _), hR.2,
    costLe_small_on (Nat.le_trans (by decide) hInv.maxBGe) (kP := 0) (kS := kS) (kB := kB) (kH := kH)
      (q0 := 0) (s0 := s0) (b0 := b0) (h0 := h0) (bM := 0) (hM := 0)
      (by simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] using hB.2.2.2.2)
      (by decide) (by decide) hkS hs0 hkB (by decide) hb0 hkH (by decide) hh0⟩

private theorem eval_mkGdhNone_on {cfg : GdhCfg} {S : Setup} {b : QueryBudget} {mOn mOff f0 : Nat} {env : FEnv} {cOver : FCost}
    (vs : GdhVMState S) (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (hOver : CostLe cOver 0 36 0 36) (h0 : env 0 = gdhVMStateToFVal vs) :
    EvalOk oracleSem (gdhFProg cfg S b) (f0 + 1) (mkGdhNone 0 0 6 7) env (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs .revealDhSecrets)
      (fun res e' c => HandleCorePost emitPrim emitSig cS cB cH mOn mOff vs .revealDhSecrets res e' (cOver + c)) := by
  rcases eval_mkGdhNone (t1 := 6) (t2 := 7) (by decide) (by decide) (by decide) h0 with ⟨e', cN, hBlk, he'0, hcN⟩
  refine EvalOk.of_evalPureBlock hBlk ?_
  simp only [HandleCorePost, isRoQuery, Bool.false_eq_true, ↓reduceIte, gdhHandleMaxCost]
  exact ⟨he'0, hSt.mono (Nat.le_succ _) (Nat.le_refl _), hRU,
    by rw [fcost_add_q, Nat.eq_zero_of_le_zero hOver.1, Nat.eq_zero_of_le_zero hcN.1]; exact Nat.zero_le _,
    fun _ _ hInv _ => ⟨hInv.mono (Nat.le_succ _) (Nat.le_refl _), trivial,
      costLe_add_overhead_on hOver (costLe_small_on (Nat.le_trans (by decide) hInv.maxBGe) (kP := 0) (kS := 0) (kB := 0) (kH := 0)
        (q0 := 0) (s0 := 6) (b0 := 0) (h0 := 12) (bM := 0) (hM := 0) (by simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] using hcN)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩⟩

/-- Exact evaluation theorem for `gdhHandleFn` (`79`) with split RO vs online `FCost` bounds,
preserving `GdhVMStructInv`, `GdhRespUsedInv`, `GdhVMInv`, `respBytesLe`, and `FVal.fitsW w`. -/
theorem eval_gdhHandleFn
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : SigDdhCostBounded qCostPrim qCostSig qCostDdh cS cB cH)
    (cfg : GdhCfg) (S : Setup) (b : QueryBudget)
    {mOn mOff fuel : Nat} (vs : GdhVMState S)
    (hSt : GdhVMStructInv S mOn mOff vs) (hRU : GdhRespUsedInv vs)
    (gq : KeyIndQuery S) (hFuel : gdhHandleFuel mOn mOff gq ≤ fuel) :
    EvalOk oracleSem (gdhFProg cfg S b) fuel gdhHandleFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq])
      (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)
      (fun res e' c =>
        let mOn' := if isRoQuery gq then mOn else mOn + 1
        let mOff' := if isRoQuery gq then mOff + 1 else mOff
        e' 0 = .tuple [gdhVMStateToFVal res.2, keyIndRespToFVal res.1] ∧
        GdhVMStructInv S mOn' mOff' res.2 ∧ GdhRespUsedInv res.2 ∧
        c.q ≤ (if isRoQuery gq then 4 * mOn + 4 else 4 * mOff + 21 * mOn + 16) ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → EmitShortSig emitSig →
          GdhVMInv S mOn mOff maxB vs → queryBytesLe maxB gq →
          GdhVMInv S mOn' mOff' maxB res.2 ∧ respBytesLe maxB res.1 ∧
          (let mc := gdhHandleMaxCost cS cB cH mOn mOff maxB gq
           CostLe c mc.q mc.steps mc.bulk mc.heap) ∧
          (∀ {w : Nat}, 64 ≤ w → SetupFits32 S → Fits w maxB → Fits w (mOn' + mOff' + 1) →
            (e' 0).fitsW w))) := by
  suffices hCore : EvalOk oracleSem (gdhFProg cfg S b) fuel gdhHandleFn.body
      (mkCalleeEnv [gdhVMStateToFVal vs, keyIndQueryToFVal gq])
      (gdhHandleSpec emitPrim emitSig emitDdh cfg b vs gq)
      (HandleCorePost emitPrim emitSig cS cB cH mOn mOff vs gq) by
    refine hCore.conseq rfl ?_
    intro res e' c h
    refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hES hESS hV hQ => ?_⟩
    have hR := h.2.2.2.2 hES hESS hV hQ
    exact ⟨hR.1, hR.2.1, hR.2.2, fun hw hS hB hM => h.1 ▸ gdhHandleRet_fitsW hw hS hB hM hR.1 hR.2.1⟩
  have hFuelPos : 1 ≤ fuel := by
    dsimp only [gdhHandleFuel] at hFuel
    cases hR : isRoQuery gq
    · rw [hR] at hFuel; simp only [Bool.false_eq_true, ↓reduceIte] at hFuel
      exact Nat.le_trans (by decide : 1 ≤ 6) (Nat.le_trans (Nat.le_add_left 6 _) hFuel)
    · rw [hR] at hFuel; simp only [↓reduceIte] at hFuel
      exact Nat.le_trans (by decide : 1 ≤ 5) (Nat.le_trans (Nat.le_add_left 5 mOn) (Nat.le_trans (Nat.le_max_left _ _) hFuel))
  obtain ⟨f0, rfl⟩ : ∃ f0, fuel = f0 + 1 := ⟨fuel - 1, (Nat.sub_add_cancel hFuelPos).symm⟩
  have hOnlineF : isRoQuery gq = false → mOff + mOn + 5 ≤ f0 := fun hR => by
    dsimp only [gdhHandleFuel] at hFuel; rw [hR] at hFuel
    simp only [Bool.false_eq_true, ↓reduceIte] at hFuel; exact Nat.le_of_succ_le_succ hFuel
  have hOnlineF2 : isRoQuery gq = false → mOn + 2 ≤ f0 := fun hR =>
    Nat.le_trans (Nat.add_le_add (Nat.le_add_left mOn mOff) (by decide : 2 ≤ 5)) (hOnlineF hR)
  have hOnlineF1 : isRoQuery gq = false → mOn + 1 ≤ f0 := fun hR =>
    Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) mOn) (hOnlineF2 hR)
  have hOnlineF0 : isRoQuery gq = false → 1 ≤ f0 := fun hR =>
    Nat.le_trans (Nat.le_add_left 1 mOn) (hOnlineF1 hR)
  cases gq with
  | roQuery secrets =>
    refine peel_until_zero (n := 5) (cPre := { steps := 5, heap := 6 }) rfl ?_
    have hRoF : max (vs.fgSessL.length + 4) (vs.roTree.height + 4) ≤ f0 := by
      dsimp only [gdhHandleFuel, isRoQuery] at hFuel; simp only [↓reduceIte] at hFuel
      exact Nat.max_le.mpr ⟨Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right hSt.fgSess_len_le_mOn 5) (Nat.le_trans (Nat.le_max_left _ _) hFuel)),
        Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_right hSt.roHeight_le 5) (Nat.le_trans (Nat.le_max_right _ _) hFuel))⟩
    refine EvalOk.call (gdhFProg_get_handleRoQuery cfg S b) rfl ?_
    refine evalOk_conseq_support (eval_gdhHandleRoQueryFn (oracleSem := oracleSem) hO hC cfg S b vs hRoF hSt secrets) ?_
    intro res e0 c0 hSup hB
    simp only [HandleCorePost, isRoQuery, ↓reduceIte, Function.update_apply, gdhHandleMaxCost, gdhRoMaxCost]
    refine ⟨hB.1, hB.2.1, gdhHandleSpec_preserves_respUsedInv cfg b hRU (.roQuery secrets) hSup,
      by simp only [fcost_add_q, Nat.zero_add]; exact hB.2.2.2.1, fun {maxB} _ _ hInv hQ => ?_⟩
    have hR := hB.2.2.1 hInv hQ
    have hH : vs.roTree.height + 1 ≤ 2 * Nat.log2 (mOff + 1) + 1 + 1 := Nat.add_le_add_right hSt.roHeight_le 1
    have hc0' : CostLe c0 (4 * mOn + 4) (mOn * (6960 * cS + 300) + 200 * (2 * Nat.log2 (mOff + 1) + 1 + 1) + 526724 * cS + 440)
        (mOn * (6960 * cB + 320) + 4 * (2 * Nat.log2 (mOff + 1) + 1 + 1) * maxB + 526724 * cB + 340)
        (mOn * (6960 * cH + 324) + 140 * (2 * Nat.log2 (mOff + 1) + 1 + 1) + 526724 * cH + 790) :=
      hB.2.2.2.mono (Nat.le_refl _)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans (Nat.mul_le_mul_left 199 hH) (Nat.mul_le_mul_right _ (by decide))) _) _) _)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hH) hQ) _) _) _)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 140 hH) _) _) _)
    exact ⟨hR.1, hR.2, ((CostLe.of_sh 5 6).add ((CostLe.of_stepk ([0, 3].length + 2)).add hc0')).poly_mono
      [mOn, 2 * Nat.log2 (mOff + 1) + 1, maxB, cS, cB, cH]
      (q1 := 0 + (0 + (4 * nv 0 + 4))) (q2 := 4 * nv 0 + 4)
      (s1 := 5 + (4 + (nv 0 * (6960 * nv 3 + 300) + 200 * (nv 1 + 1) + 526724 * nv 3 + 440)))
      (s2 := nv 0 * (6960 * nv 3 + 300) + 200 * (nv 1 + 1) + 526724 * nv 3 + 460)
      (b1 := 0 + (0 + (nv 0 * (6960 * nv 4 + 320) + 4 * (nv 1 + 1) * nv 2 + 526724 * nv 4 + 340)))
      (b2 := nv 0 * (6960 * nv 4 + 320) + 4 * (nv 1 + 1) * nv 2 + 526724 * nv 4 + 340)
      (h1 := 6 + (0 + (nv 0 * (6960 * nv 5 + 324) + 140 * (nv 1 + 1) + 526724 * nv 5 + 790)))
      (h2 := nv 0 * (6960 * nv 5 + 324) + 140 * (nv 1 + 1) + 526724 * nv 5 + 800)⟩
  | initPrin u =>
    refine peel_until_zero (n := 30) (cPre := { steps := 14, heap := 18 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .initPrin u) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleInitPrin cfg S b) rfl hRU ?_
    refine (eval_gdhHandleInitPrinFn (oracleSem := oracleSem) hO hC cfg S b (hOnlineF1 rfl) vs hSt u).conseq rfl
      (fun res e0 c0 h => ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 (Nat.le_trans (by decide : 1 ≤ 16) (Nat.le_add_left 16 _)),
        fun hES _ hInv _ => let r := h.2.2.2 hES hInv
          ⟨r.1, r.2.1, costLe_small_on (Nat.le_trans (by decide) hInv.maxBGe) (kP := 1) (kS := 10) (kB := 0) (kH := 12) (q0 := 1) (s0 := 160) (b0 := 48) (h0 := 224) (bM := 0) (hM := 0)
            (by simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] using r.2.2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩)
  | corruptIK u =>
    refine peel_until_zero (n := 30) (cPre := { steps := 17, heap := 22 }) rfl ?_
    refine call_zeroq_on (S := S) (b := b) (gq := .corruptIK u) (kS := 34) (kB := 4) (kH := 40) (s0 := 80) (b0 := 16) (h0 := 96) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleCorruptIK cfg S b) rfl hRU ?_
    exact eval_gdhHandleCorruptIKFn (oracleSem := oracleSem) cfg S b (hOnlineF2 rfl) vs hSt u
  | genSPK u j =>
    refine peel_until_zero (n := 30) (cPre := { steps := 19, heap := 22 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .genSPK u j) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleGenSPK cfg S b) rfl hRU ?_
    refine (eval_gdhHandleGenSPKFn (oracleSem := oracleSem) hO hC cfg S b (hOnlineF2 rfl) vs hSt u j).conseq rfl
      (fun res e0 c0 h => ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 (Nat.le_trans (by decide : 4 ≤ 16) (Nat.le_add_left 16 _)),
        fun hES hESS hInv _ => let r := h.2.2.2 hES hESS hInv
          ⟨r.1, r.2.1, costLe_small_on (Nat.le_trans (by decide) hInv.maxBGe) (kP := 4) (kS := 24) (kB := 0) (kH := 28) (q0 := 4) (s0 := 512) (b0 := 80) (h0 := 544) (bM := 2) (hM := 2) (by simpa only [Nat.zero_mul, Nat.add_zero] using r.2.2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩)
  | genOPK u j o =>
    refine peel_until_zero (n := 30) (cPre := { steps := 18, heap := 18 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .genOPK u j o) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleGenOPK cfg S b) rfl hRU ?_
    refine (eval_gdhHandleGenOPKFn (oracleSem := oracleSem) hO hC cfg S b (hOnlineF1 rfl) vs hSt u j o).conseq rfl
      (fun res e0 c0 h => ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 (Nat.le_trans (by decide : 1 ≤ 16) (Nat.le_add_left 16 _)),
        fun hES _ hInv _ => let r := h.2.2.2 hES hInv
          ⟨r.1, r.2.1, costLe_small_on (Nat.le_trans (by decide) hInv.maxBGe) (kP := 1) (kS := 18) (kB := 0) (kH := 20) (q0 := 1) (s0 := 150) (b0 := 48) (h0 := 200) (bM := 0) (hM := 0) (by simpa only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] using r.2.2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩)
  | initiateOPK u i bundle =>
    refine peel_until_zero (n := 30) (cPre := { steps := 26, heap := 31 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .initiateOPK u i bundle) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleInitiate cfg S b) rfl hRU ?_
    refine (eval_gdhHandleInitiateFn (oracleSem := oracleSem) hO hC cfg S b vs true (.sendOPK u i) u bundle trivial hSt (hOnlineF rfl)).conseq rfl
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun hES _ hInv hQ => let r := h.2.2.2 hES hInv hQ
        ⟨r.1, r.2.1, r.2.2.mono (Nat.le_refl _) (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) (Nat.le_refl _)⟩⟩)
  | initiateNoOPK u i bundle =>
    refine peel_until_zero (n := 30) (cPre := { steps := 26, heap := 31 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .initiateNoOPK u i bundle) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleInitiate cfg S b) rfl hRU ?_
    refine (eval_gdhHandleInitiateFn (oracleSem := oracleSem) hO hC cfg S b vs false (.sendNoOPK u i) u bundle trivial hSt (hOnlineF rfl)).conseq rfl
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, fun hES _ hInv hQ => let r := h.2.2.2 hES hInv hQ
        ⟨r.1, r.2.1, r.2.2.mono (Nat.le_refl _) (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) (Nat.le_refl _)⟩⟩)
  | acceptOPK k j o hdr =>
    refine peel_until_zero (n := 30) (cPre := { steps := 21, heap := 20 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .acceptOPK k j o hdr) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleAccept cfg S b) rfl hRU ?_
    refine (eval_gdhHandleAcceptFn (oracleSem := oracleSem) hO hC cfg S b vs true k j o.val (.recvOPK k j o) hdr ⟨fun _ => ⟨o, rfl, rfl⟩, fun h => by cases h⟩ hSt hRU (hOnlineF rfl)).conseq rfl
      (fun _ _ _ h => ⟨h.1, h.2.1, Nat.le_trans h.2.2.2.1 (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right mOn (by decide)) _) (by decide)),
        fun hES _ hInv hQ => let r := h.2.2.2.2 hES hInv hQ; ⟨r.1, r.2.1, costLe_accept_to_on r.2.2⟩⟩)
  | acceptNoOPK k j l hdr =>
    refine peel_until_zero (n := 30) (cPre := { steps := 24, heap := 24 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .acceptNoOPK k j l hdr) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleAccept cfg S b) rfl hRU ?_
    refine (eval_gdhHandleAcceptFn (oracleSem := oracleSem) hO hC cfg S b vs false k j l.val (.recvNoOPK k j l) hdr ⟨(fun h => by cases h), fun _ => ⟨l, rfl, rfl⟩⟩ hSt hRU (hOnlineF rfl)).conseq rfl
      (fun _ _ _ h => ⟨h.1, h.2.1, Nat.le_trans h.2.2.2.1 (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right mOn (by decide)) _) (by decide)),
        fun hES _ hInv hQ => let r := h.2.2.2.2 hES hInv hQ; ⟨r.1, r.2.1, costLe_accept_to_on r.2.2⟩⟩)
  | testSession sid =>
    refine peel_until_zero (n := 30) (cPre := { steps := 17, heap := 22 }) rfl ?_
    refine call_zeroq_on (S := S) (b := b) (gq := .testSession sid) (kS := 94) (kB := 13) (kH := 94) (s0 := 140) (b0 := 20) (h0 := 160) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleTestSess cfg S b) rfl hRU ?_
    exact eval_gdhHandleTestSessFn (oracleSem := oracleSem) cfg S b (hOnlineF2 rfl) vs hSt sid
  | revealDhSecrets =>
    refine peel_until_zero (n := 14) (cPre := { steps := 14, heap := 18 }) rfl ?_
    exact eval_mkGdhNone_on vs hSt hRU ⟨by decide, by decide, by decide, by decide⟩ rfl
  | revealSessionKey sid =>
    refine peel_until_zero (n := 30) (cPre := { steps := 17, heap := 22 }) rfl ?_
    refine call_zeroq_on (S := S) (b := b) (gq := .revealSessionKey sid) (kS := 94) (kB := 13) (kH := 94) (s0 := 120) (b0 := 20) (h0 := 140) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleRevealSess cfg S b) rfl hRU ?_
    exact eval_gdhHandleRevealSessFn (oracleSem := oracleSem) cfg S b (hOnlineF2 rfl) vs hSt sid
  | registerKey sk =>
    refine peel_until_zero (n := 30) (cPre := { steps := 20, heap := 26 }) rfl ?_
    refine call_handler_on (S := S) (b := b) (gq := .registerKey sk) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleRegisterKey cfg S b) rfl hRU ?_
    refine (eval_gdhHandleRegisterKeyFn (oracleSem := oracleSem) hO hC cfg S b (hOnlineF0 rfl) vs hSt sk).conseq rfl
      (fun res e0 c0 h => ⟨h.1, h.2.1, Nat.le_trans h.2.2.1 (Nat.le_trans (by decide : 2 ≤ 16) (Nat.le_add_left 16 _)),
        fun hES _ hInv _ => let r := h.2.2.2 hES hInv
          ⟨r.1, r.2.1, costLe_small_on (Nat.le_trans (by decide) hInv.maxBGe) (kP := 2) (kS := 0) (kB := 0) (kH := 0) (q0 := 2) (s0 := 32) (b0 := 16) (h0 := 48) (bM := 0) (hM := 0) (by simpa only [Nat.zero_mul, Nat.add_zero] using r.2.2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩⟩)
  | revealSpkSk u j =>
    refine peel_until_zero (n := 30) (cPre := { steps := 22, heap := 26 }) rfl ?_
    refine call_zeroq_on (S := S) (b := b) (gq := .revealSpkSk u j) (kS := 14) (kB := 0) (kH := 16) (s0 := 36) (b0 := 0) (h0 := 40) rfl ⟨by decide, by decide, by decide, by decide⟩ (gdhFProg_get_handleRevealSpkSk cfg S b) rfl hRU ?_
    change EvalOk _ _ _ _ (mkCalleeEnv [gdhVMStateToFVal vs, .nat u.val, .nat j.val]) (gdhHandleRevealSpkSkSpec vs u j) _
    simpa only [Nat.zero_mul, Nat.zero_add] using eval_gdhHandleRevealSpkSkFn (oracleSem := oracleSem) cfg S b (hOnlineF1 rfl) vs hSt u j

end EvalHandle

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.GdhEvalHandle
