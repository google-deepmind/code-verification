/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import

/-!
# Base Encoders, State Invariants, and `SigDdh` Lifting Bridge for `SigProg`

Provides the semantic foundation for evaluating `sigFProg`:
* Value encoders (`fgPoSToFVal`, `fgPatchEntryToFVal`, `sigVMStateToFVal`) for the 20-field
  `SigVMState S` tuple with the single AVL RO tree at slot `9`.
* Shadow-AVL inductive invariant (`FgListRelAt`, `SigShadowInv`) coupling `fgL`, `rawRoCache`,
  `roTree`, `fgSess`, and `fgCtr`, plus `SigVMInv` / `SigVMStructInv`, `fitsW`, and size bounds.
* Program lookup lemmas and zero-duplication lifting of `ShcrKoskHelpers` & `ShcrPartnerRoHelpers`
  (`pow8Eq`, `sampleKemKeyGen`, `checkBundleSigs`, `findHonestPrin`, `isAdvReg`, `koskBundleOk`,
  `findPartner`) onto `SigDdhW` via `SigDdhLib.evalFStmt_primSigDdh_eq_unlift`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase

public section

open MainSecurity (Fits)
open _root_.SignalPqxdh (Bytes DRKey HandshakeHdr KeyIndInitiatorEntry KeyIndRespEntry KeyIndState
  OpkEntry PreKeyBundleInput PrimQuery PrincipalEntry QueryBudget SessionId Setup
  SpkBundleEntry primSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.SignalPqxdh.Security.FgGapDh (FgKeyIndSimState FgPatchEntry FgPoS parseRoSecrets)
open _root_.SignalPqxdh.Security.Sig1Key (Sig1KeySimState)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (Sig1KeyActiveSimState)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FFunc FProg FStmt FVal OracleHandler
  evalFStmt mkCalleeEnv)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Avl (AvlTree)
open Computational.Proofs.WordRAMVM.FunVM.Lib.Crypto (bytesPairToFVal checkBundleSigsFn drKeyToFVal
  idCheckBundleSigs idEncodeEC idEncodeKEM idPow8Eq idPrimPow8 idSampleDRKey96 idSampleKemKeyGen
  optToFVal pow8EqFn primAnsCap primAnsToFVal primQueryArgs primQueryCap primQueryTag
  sampleDRKey96Fn sampleKemKeyGenFn seqList)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.Common.SigDdhLib (DdhCostBounded
  HandlesSigDdhOracle NoOracleStmt PrimSigDdhInstalled SigCostBounded SigDdhW StmtCallsIn
  cryptoInstalled_unliftPrimCryptoProg evalFStmt_primSigDdh_eq_unlift eval_checkBundleSigsFn_sigDdh
  eval_pow8EqFn_sigDdh eval_primSigDdhFn_ok eval_sampleKemKeyGenFn_sigDdh handlesPrimOracle_lower
  lowerPrimHandler primSigDdhCryptoFns primSigDdhFnOf primSigDdhInstalled_lookup
  primSigDdhInstalled_primFn primSigDdhOverhead unliftPrimCryptoProg)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrProg (avlBaseId cryptoBaseId
  findHonestPrinFn findOpkByKeyFn findPartnerFn findPrinByIdFn findSpkByKeyFn hasBytesFn
  hasSeenKyberFn hasTripleFn idFindHonestPrin idFindOpkByKey idFindPartner idFindSpkByKey
  idHasBytes idHasSeenKyber idHasTriple idIsAdvReg idIsGameOpk idIsGameSpk idKoskBundleOk
  idSessionPartner isAdvRegFn isGameOpkFn isGameSpkFn koskBundleOkFn revListFn sessionIdToFVal
  sessionPartnerFn sidEqFn)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrEvalBase (EvalOk PrimCostBounded
  bundleBytesLe drKeyToFVal_fitsW evalPureBlock evalPurePrefix hdrBytesLe initSessToFVal
  opkEntryToFVal preKeyBundleToFVal_fitsW prinEntryToFVal respSessToFVal sampleBoolVM
  seenKyberToFVal sessionIdToFVal_fitsW spkEntryToFVal tripleToFVal)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrKoskHelpers (EmitShort
  checkBundleSigsSpec eval_checkBundleSigs_ok eval_findHonestPrinFn eval_isAdvRegFn
  eval_isGameOpkFn eval_isGameSpkFn eval_koskBundleOkFn eval_pow8Eq_ok eval_sampleDRKey96_ok
  eval_sampleKemKeyGen_ok findHonestPrinSpec isAdvRegSpec isGameOpkSpec isGameSpkSpec
  koskBundleOkSpec primCap_pow8_le primUnitBulk primUnitHeap primUnitStep qCostAt_le_of_cap
  sampleKemKeyGenSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.ShcrPartnerRoHelpers (HasPartnerFields
  PartnerFields eval_findPartnerFn eval_sessionPartnerFn findPartnerSpec sessionPartnerSpec)
open Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigProg (effTargetOrd idSigAcceptFinish
  idSigComputePos idSigDdhEq idSigExtractForgery idSigFgEntryMatches idSigFgPatchOnline
  idSigFindPrinById idSigFindSessBySid idSigFinish idSigHandle idSigHandleAccept
  idSigHandleCorruptIK idSigHandleGenOPK idSigHandleGenSPK idSigHandleInitPrin idSigHandleInitiate
  idSigHandleRegisterKey idSigHandleRevealSess idSigHandleRevealSpkSk idSigHandleRoQuery
  idSigHandleTestSess idSigInit idSigInitiateFinish idSigLookupSpkSk idSigMapConsumeOpk
  idSigMapCorruptPrin idSigMapMarkSess idSigMkPairPos idSigMkSecretPos idSigRevList idSigSidEq
  idSigSpkMinted sigAcceptFinishFn sigComputePosFn sigDdhEqFn sigExtractForgeryFn sigFProg
  sigFProg_getElem_tail sigFProg_primSigDdhInstalled sigFgEntryMatchesFn sigFgPatchOnlineFn
  sigFindSessBySidFn sigFinishFn sigHandleAcceptFn sigHandleCorruptIKFn sigHandleFn
  sigHandleGenOPKFn sigHandleGenSPKFn sigHandleInitPrinFn sigHandleInitiateFn
  sigHandleRegisterKeyFn sigHandleRevealSessFn sigHandleRevealSpkSkFn sigHandleRoQueryFn
  sigHandleTestSessFn sigInitFn sigInitiateFinishFn sigLookupSpkSkFn sigMapConsumeOpkFn
  sigMapCorruptPrinFn sigMapMarkSessFn sigMkPairPosFn sigMkSecretPosFn sigSpkMintedFn)

/-! ## 1. Value Encoders & `SigVMState` -/

@[expose] def fgPoSToFVal : FgPoS → FVal
  | .secret z c => .tagged 0 (.tuple [.bytes z, .bool c])
  | .pair p1 p2 w1 w2 => .tagged 1 (.tuple [.bytes p1, .bytes p2, .bytes w1, .bytes w2])

@[expose] def fgPatchEntryToFVal (e : FgPatchEntry) : FVal :=
  .tuple [fgPoSToFVal e.pos1, fgPoSToFVal e.pos2, fgPoSToFVal e.pos3,
    optToFVal fgPoSToFVal e.pos4?, .bytes e.ss, drKeyToFVal e.dk]

@[expose] def fgSessEntryToFVal (p : Nat × FgPatchEntry) : FVal :=
  .tuple [.nat p.1, fgPatchEntryToFVal p.2]

@[expose] def advKeyPowToFVal (p : Bytes × Bytes) : FVal :=
  .tuple [.bytes p.1, .bytes p.2]

@[expose] def roTreeValToFVal (p : Nat × DRKey) : FVal :=
  .tuple [.nat p.1, drKeyToFVal p.2]

/-- Pure simulator state of `sigFProg`: active 1-key `Sig` state plus shadow-AVL `roTree`,
    timestamped online entries `fgSess`, and monotonic entry counter `fgCtr`. -/
structure SigVMState (S : Setup) where
  st     : Sig1KeyActiveSimState S
  roTree : AvlTree
  fgSess : List (Nat × FgPatchEntry)
  fgCtr  : Nat

/-- 20-field `FVal.tuple` encoding of `SigVMState S` with the single AVL tree at index `9`. -/
@[expose] def sigVMStateToFVal {S : Setup} (vs : SigVMState S) : FVal :=
  let b := vs.st.inner.fg.base
  .tuple [
    .bool b.secb,
    .list (b.principals.map fun e => prinEntryToFVal e.1 e.2),
    .list (b.spkBundles.map fun e => spkEntryToFVal e.1 e.2),
    .list (b.opkEntries.map fun e => opkEntryToFVal e.1 e.2),
    .list (b.sessions.map initSessToFVal),
    .list (b.respSessions.map respSessToFVal),
    .list (b.usedRecvOPK.map tripleToFVal),
    .list (b.usedRecvNoOPK.map tripleToFVal),
    .list (b.seenKyberBaseKeys.map seenKyberToFVal),
    vs.roTree.toFVal,
    .list (vs.st.inner.fg.advKeyPows.map fun p => .bytes p.2),
    .list (vs.st.inner.fg.advKeyPows.map advKeyPowToFVal),
    .list (vs.st.inner.fg.fgL.map fgPatchEntryToFVal),
    .list (vs.fgSess.map fgSessEntryToFVal),
    .nat vs.fgCtr,
    .nat b.principals.length,
    optToFVal FVal.nat vs.st.resolvedPrin?,
    .bytes vs.st.inner.targetPk,
    .nat vs.st.inner.signBudget,
    optToFVal bytesPairToFVal vs.st.inner.forgery ]

/-! ## 2. Shadow-AVL Invariant (`FgListRelAt`, `SigShadowInv`) & `SigVMInv` -/

/-- `e` is a parsed-RO entry for secret byte string `s`. -/
@[expose] def IsParsedEntry (s : Bytes) (e : FgPatchEntry) : Prop :=
  ∃ d1 d2 d3 d4? ss, parseRoSecrets s = some (d1, d2, d3, d4?, ss) ∧
    (∃ c1, e.pos1 = .secret d1 c1) ∧ (∃ c2, e.pos2 = .secret d2 c2) ∧
    (∃ c3, e.pos3 = .secret d3 c3) ∧
    (match d4?, e.pos4? with
     | none, none => True
     | some d4, some (.secret z4 _) => z4 = d4
     | _, _ => False) ∧
    e.ss = ss

/-- Parsed entries in `roTree` strictly before `ctr` carry `(ctr', dk')` with `ctr' < ctr`. -/
@[expose] def ParsedRoBelow (roTree : AvlTree) (ctr : Nat) : Prop :=
  ∀ s v, (parseRoSecrets s).isSome = true → roTree.lookup s = some v →
    ∃ ctr' dk', v = roTreeValToFVal (ctr', dk') ∧ ctr' < ctr

/-- Clean inductive partition of `fgL` (newest-first, timestamps `ctr - 1, ..., 0`) into online
    entries `fgSess` and parsed-RO entries recorded in `roTree`. -/
inductive FgListRelAt (roTree : AvlTree) : Nat → List FgPatchEntry → List (Nat × FgPatchEntry) → Prop
  | nil : FgListRelAt roTree 0 [] []
  | consSess {ctr : Nat} {e : FgPatchEntry} {fgL : List FgPatchEntry}
      {fgSess : List (Nat × FgPatchEntry)} :
      (∀ s ctr' dk', (parseRoSecrets s).isSome = true →
        roTree.lookup s = some (roTreeValToFVal (ctr', dk')) → ctr' ≠ ctr) →
      FgListRelAt roTree ctr fgL fgSess →
      FgListRelAt roTree (ctr + 1) (e :: fgL) ((ctr, e) :: fgSess)
  | consRo {ctr : Nat} {s : Bytes} {e : FgPatchEntry} {fgL : List FgPatchEntry}
      {fgSess : List (Nat × FgPatchEntry)} :
      IsParsedEntry s e →
      roTree.lookup s = some (roTreeValToFVal (ctr, e.dk)) →
      (∀ s' ctr' dk', s' ≠ s → (parseRoSecrets s').isSome = true →
        roTree.lookup s' = some (roTreeValToFVal (ctr', dk')) → ctr' ≠ ctr) →
      FgListRelAt roTree ctr fgL fgSess →
      FgListRelAt roTree (ctr + 1) (e :: fgL) fgSess

theorem FgListRelAt.fgL_length {roTree : AvlTree} {ctr : Nat} {fgL : List FgPatchEntry}
    {fgSess : List (Nat × FgPatchEntry)} (h : FgListRelAt roTree ctr fgL fgSess) :
    fgL.length = ctr := by
  induction h with
  | nil => rfl
  | consSess _ _ ih => simp only [List.length_cons, ih]
  | consRo _ _ _ _ ih => simp only [List.length_cons, ih]

theorem FgListRelAt.fgSess_ts_lt {roTree : AvlTree} {ctr : Nat} {fgL : List FgPatchEntry}
    {fgSess : List (Nat × FgPatchEntry)} (h : FgListRelAt roTree ctr fgL fgSess) :
    ∀ p ∈ fgSess, p.1 < ctr := by
  induction h with
  | nil => intro _ hp; cases hp
  | consSess _ _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih p hmem)
  | consRo _ _ _ _ ih => intro p hp; exact Nat.lt_succ_of_lt (ih p hp)

theorem FgListRelAt.fgSess_mem_fgL {roTree : AvlTree} {ctr : Nat} {fgL : List FgPatchEntry}
    {fgSess : List (Nat × FgPatchEntry)} (h : FgListRelAt roTree ctr fgL fgSess) :
    ∀ p ∈ fgSess, p.2 ∈ fgL := by
  induction h with
  | nil => intro _ hp; cases hp
  | consSess _ _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih p hmem)
  | consRo _ _ _ _ ih => intro p hp; exact List.mem_cons_of_mem _ (ih p hp)

theorem FgListRelAt.lift_insert_at {roTree roTree' : AvlTree} {sNew : Bytes} {ctrNew : Nat}
    {dkNew : DRKey}
    (hNone : roTree.lookup sNew = none)
    (hAt : roTree'.lookup sNew = some (roTreeValToFVal (ctrNew, dkNew)))
    (hSame : ∀ s, s ≠ sNew → roTree'.lookup s = roTree.lookup s)
    {ctr : Nat} {fgL : List FgPatchEntry} {fgSess : List (Nat × FgPatchEntry)}
    (hLe : ctr ≤ ctrNew) (hRel : FgListRelAt roTree ctr fgL fgSess) :
    FgListRelAt roTree' ctr fgL fgSess := by
  induction hRel with
  | nil => exact .nil
  | @consSess c e l s hNe _ ih =>
      have hcLt : c < ctrNew := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) hLe
      refine .consSess (fun s' c' d' hs' hL' => ?_) (ih (Nat.le_of_lt hcLt))
      by_cases hEq : s' = sNew
      · subst hEq; rw [hAt, Option.some.injEq] at hL'
        have hcEq : c' = ctrNew := by
          simp only [roTreeValToFVal, FVal.tuple.injEq, List.cons.injEq, FVal.nat.injEq] at hL'
          exact hL'.1.symm
        rw [hcEq]; exact Nat.ne_of_gt hcLt
      · rw [hSame s' hEq] at hL'; exact hNe s' c' d' hs' hL'
  | @consRo c s0 e l s hP hLk hOth _ ih =>
      have hcLt : c < ctrNew := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) hLe
      have hs0Ne : s0 ≠ sNew := fun hEq => by subst hEq; rw [hNone] at hLk; cases hLk
      refine .consRo hP (by rw [hSame s0 hs0Ne]; exact hLk) (fun s' c' d' hsNe hs' hL' => ?_)
        (ih (Nat.le_of_lt hcLt))
      by_cases hEq : s' = sNew
      · subst hEq; rw [hAt, Option.some.injEq] at hL'
        have hcEq : c' = ctrNew := by
          simp only [roTreeValToFVal, FVal.tuple.injEq, List.cons.injEq, FVal.nat.injEq] at hL'
          exact hL'.1.symm
        rw [hcEq]; exact Nat.ne_of_gt hcLt
      · rw [hSame s' hEq] at hL'; exact hOth s' c' d' hsNe hs' hL'

theorem FgListRelAt.lift_insert_unparsed {roTree roTree' : AvlTree} {sNew : Bytes}
    (hUnp : parseRoSecrets sNew = none)
    (hSame : ∀ s, s ≠ sNew → roTree'.lookup s = roTree.lookup s)
    {ctr : Nat} {fgL : List FgPatchEntry} {fgSess : List (Nat × FgPatchEntry)}
    (hRel : FgListRelAt roTree ctr fgL fgSess) :
    FgListRelAt roTree' ctr fgL fgSess := by
  induction hRel with
  | nil => exact .nil
  | consSess hNe _ ih =>
      refine .consSess (fun s' c' d' hs' hL' => ?_) ih
      have hEq : s' ≠ sNew := fun h => by rw [h, hUnp] at hs'; cases hs'
      rw [hSame s' hEq] at hL'; exact hNe s' c' d' hs' hL'
  | @consRo _ s0 _ _ _ hP hLk hOth _ ih =>
      have hs0Ne : s0 ≠ sNew := fun h => by
        rcases hP with ⟨_, _, _, _, _, hPr, _⟩; rw [h, hUnp] at hPr; cases hPr
      refine .consRo hP (by rw [hSame s0 hs0Ne]; exact hLk) (fun s' c' d' hsNe hs' hL' => ?_) ih
      have hEq : s' ≠ sNew := fun h => by rw [h, hUnp] at hs'; cases hs'
      rw [hSame s' hEq] at hL'; exact hOth s' c' d' hsNe hs' hL'

/-- Shadow-AVL invariant relating `fgL`, `rawRoCache`, `roTree`, `fgSess`, and `fgCtr`. -/
structure SigShadowInv (fgL : List FgPatchEntry) (rawRoCache : List (Bytes × DRKey))
    (roTree : AvlTree) (fgSess : List (Nat × FgPatchEntry)) (fgCtr : Nat) : Prop where
  roTree_wf    : roTree.wf
  listRel      : FgListRelAt roTree fgCtr fgL fgSess
  parsed_below : ParsedRoBelow roTree fgCtr
  unparsed_ro  : ∀ s, parseRoSecrets s = none →
    roTree.lookup s = (rawRoCache.find? (fun p => p.1 == s)).map (fun p => roTreeValToFVal (0, p.2))

theorem sigShadowInv_empty : SigShadowInv [] [] .empty [] 0 :=
  ⟨trivial, .nil, (fun _ _ _ hL => by cases hL), fun _ _ => rfl⟩

/-- Byte-length bounds on `FgPoS`: all byte fields `≤ maxB`, and secret/pow8 inner fields `≤ 2^14`. -/
@[expose] def fgPoSBytesLe (maxB : Nat) : FgPoS → Prop
  | .secret z _ => z.length ≤ 2 ^ 14 ∧ z.length ≤ maxB
  | .pair p1 p2 w1 w2 => p1.length ≤ maxB ∧ p2.length ≤ maxB ∧
      w1.length ≤ 2 ^ 14 ∧ w1.length ≤ maxB ∧ w2.length ≤ 2 ^ 14 ∧ w2.length ≤ maxB

/-- Byte-length bounds on `FgPatchEntry`: `ss` and `dk` are `≤ 2^14` and `≤ maxB`. -/
@[expose] def fgPatchEntryBytesLe (maxB : Nat) (e : FgPatchEntry) : Prop :=
  fgPoSBytesLe maxB e.pos1 ∧ fgPoSBytesLe maxB e.pos2 ∧ fgPoSBytesLe maxB e.pos3 ∧
    (∀ p4, e.pos4? = some p4 → fgPoSBytesLe maxB p4) ∧
    e.ss.length ≤ 2 ^ 14 ∧ e.ss.length ≤ maxB ∧
    e.dk.rootKey.length ≤ maxB ∧ e.dk.chainKey.length ≤ maxB ∧ e.dk.pqrKey.length ≤ maxB

/-- Full size + byte-length + shadow-AVL invariant for `SigVMState S`. -/
structure SigVMInv (S : Setup) (mOn mOff maxB : Nat) (vs : SigVMState S) : Prop where
  shadow          : SigShadowInv vs.st.inner.fg.fgL vs.st.inner.fg.rawRoCache vs.roTree vs.fgSess vs.fgCtr
  roSize          : vs.roTree.size ≤ mOff
  roKey_le        : vs.roTree.AllKV (fun k _ => k.length ≤ maxB)
  roVal_le        : vs.roTree.AllKV (fun _ v => ∃ ctr dk, v = roTreeValToFVal (ctr, dk) ∧
    ctr ≤ vs.fgCtr ∧ dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB)
  fgCtr_le        : vs.fgCtr ≤ mOff + mOn
  fgSess_len      : vs.fgSess.length ≤ mOn
  fgL_bytes       : ∀ e ∈ vs.st.inner.fg.fgL, fgPatchEntryBytesLe maxB e
  prin_nodup      : (vs.st.inner.fg.base.principals.map Prod.fst).Nodup
  prin_lt         : ∀ e ∈ vs.st.inner.fg.base.principals, e.1 < S.N_id
  prin_len_on     : vs.st.inner.fg.base.principals.length ≤ mOn
  prin_sig_eq     : ∀ e ∈ vs.st.inner.fg.base.principals,
    e.2.secIKAsign = e.2.secIKA0 ∧ e.2.ikSignPk = e.2.ikAPk
  prin_bytes      : ∀ e ∈ vs.st.inner.fg.base.principals,
    e.2.secIKA0.length ≤ maxB ∧ e.2.ikAPk.length ≤ maxB
  resolved_lt     : ∀ u, vs.st.resolvedPrin? = some u → u < S.N_id
  spk_nodup       : (vs.st.inner.fg.base.spkBundles.map Prod.fst).Nodup
  spk_lt          : ∀ e ∈ vs.st.inner.fg.base.spkBundles, e.1.1 < S.N_id ∧ e.1.2 < S.N_recv
  spk_len_on      : vs.st.inner.fg.base.spkBundles.length ≤ mOn
  spk_bytes       : ∀ e ∈ vs.st.inner.fg.base.spkBundles,
    e.2.spkSk.length ≤ maxB ∧ e.2.spkPk.length ≤ maxB ∧
    e.2.pqspkSk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB
  opk_nodup       : (vs.st.inner.fg.base.opkEntries.map Prod.fst).Nodup
  opk_lt          : ∀ e ∈ vs.st.inner.fg.base.opkEntries,
    e.1.1 < S.N_id ∧ e.1.2.1 < S.N_recv ∧ e.1.2.2 < S.N_opk
  opk_len_on      : vs.st.inner.fg.base.opkEntries.length ≤ mOn
  opk_bytes       : ∀ e ∈ vs.st.inner.fg.base.opkEntries,
    e.2.opkSk.length ≤ maxB ∧ e.2.opkPk.length ≤ maxB
  sess_nodup      : (vs.st.inner.fg.base.sessions.map (·.sid)).Nodup
  sess_len_on     : vs.st.inner.fg.base.sessions.length ≤ mOn
  sess_bytes      : ∀ s ∈ vs.st.inner.fg.base.sessions,
    s.peerIkPk.length ≤ maxB ∧ s.peerSpkPk.length ≤ maxB ∧
    (∀ pk, s.peerOpkPk? = some pk → pk.length ≤ maxB) ∧ s.peerPqspkPk.length ≤ maxB ∧
    s.hdr.ikAPk.length ≤ maxB ∧ s.hdr.ekAPk.length ≤ maxB ∧ s.hdr.kemCt.length ≤ maxB ∧
    s.drKeyReal.rootKey.length ≤ maxB ∧ s.drKeyReal.chainKey.length ≤ maxB ∧ s.drKeyReal.pqrKey.length ≤ maxB ∧
    s.drKeyRand.rootKey.length ≤ maxB ∧ s.drKeyRand.chainKey.length ≤ maxB ∧ s.drKeyRand.pqrKey.length ≤ maxB
  resp_nodup      : (vs.st.inner.fg.base.respSessions.map (·.sid)).Nodup
  resp_len_on     : vs.st.inner.fg.base.respSessions.length ≤ mOn
  resp_bytes      : ∀ r ∈ vs.st.inner.fg.base.respSessions,
    r.respIkPk.length ≤ maxB ∧ r.spkPk.length ≤ maxB ∧
    (∀ pk, r.opkPk? = some pk → pk.length ≤ maxB) ∧ r.pqspkPk.length ≤ maxB ∧
    r.hdr.ikAPk.length ≤ maxB ∧ r.hdr.ekAPk.length ≤ maxB ∧ r.hdr.kemCt.length ≤ maxB ∧
    r.drKeyReal.rootKey.length ≤ maxB ∧ r.drKeyReal.chainKey.length ≤ maxB ∧ r.drKeyReal.pqrKey.length ≤ maxB ∧
    r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB
  usedOpk_len     : vs.st.inner.fg.base.usedRecvOPK.length ≤ mOn
  usedOpk_lt      : ∀ t ∈ vs.st.inner.fg.base.usedRecvOPK,
    t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk
  usedNoOpk_len   : vs.st.inner.fg.base.usedRecvNoOPK.length ≤ mOn
  usedNoOpk_lt    : ∀ t ∈ vs.st.inner.fg.base.usedRecvNoOPK,
    t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk
  seenKyber_len   : vs.st.inner.fg.base.seenKyberBaseKeys.length ≤ mOn
  seenKyber_lt    : ∀ t ∈ vs.st.inner.fg.base.seenKyberBaseKeys, t.1 < S.N_id ∧ t.2.2.2.length ≤ maxB
  advKeyPows_len  : vs.st.inner.fg.advKeyPows.length ≤ mOn
  advKeyPows_bytes : ∀ p ∈ vs.st.inner.fg.advKeyPows, p.1.length ≤ maxB ∧ p.2.length ≤ maxB
  targetPk_le     : vs.st.inner.targetPk.length ≤ maxB
  forgery_bytes   : ∀ fg, vs.st.inner.forgery = some fg → fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB

/-- Byte-length-free structural invariant for equivalence and query-budget proofs without `ShortAnsAt`. -/
structure SigVMStructInv (S : Setup) (mOn mOff : Nat) (vs : SigVMState S) : Prop where
  shadow          : SigShadowInv vs.st.inner.fg.fgL vs.st.inner.fg.rawRoCache vs.roTree vs.fgSess vs.fgCtr
  roSize          : vs.roTree.size ≤ mOff
  roVal_form      : vs.roTree.AllKV (fun _ v => ∃ ctr dk, v = roTreeValToFVal (ctr, dk) ∧ ctr ≤ vs.fgCtr)
  fgCtr_le        : vs.fgCtr ≤ mOff + mOn
  fgSess_len      : vs.fgSess.length ≤ mOn
  prin_nodup      : (vs.st.inner.fg.base.principals.map Prod.fst).Nodup
  prin_lt         : ∀ e ∈ vs.st.inner.fg.base.principals, e.1 < S.N_id
  prin_len_on     : vs.st.inner.fg.base.principals.length ≤ mOn
  prin_sig_eq     : ∀ e ∈ vs.st.inner.fg.base.principals,
    e.2.secIKAsign = e.2.secIKA0 ∧ e.2.ikSignPk = e.2.ikAPk
  resolved_lt     : ∀ u, vs.st.resolvedPrin? = some u → u < S.N_id
  spk_nodup       : (vs.st.inner.fg.base.spkBundles.map Prod.fst).Nodup
  spk_lt          : ∀ e ∈ vs.st.inner.fg.base.spkBundles, e.1.1 < S.N_id ∧ e.1.2 < S.N_recv
  spk_len_on      : vs.st.inner.fg.base.spkBundles.length ≤ mOn
  opk_nodup       : (vs.st.inner.fg.base.opkEntries.map Prod.fst).Nodup
  opk_lt          : ∀ e ∈ vs.st.inner.fg.base.opkEntries,
    e.1.1 < S.N_id ∧ e.1.2.1 < S.N_recv ∧ e.1.2.2 < S.N_opk
  opk_len_on      : vs.st.inner.fg.base.opkEntries.length ≤ mOn
  sess_nodup      : (vs.st.inner.fg.base.sessions.map (·.sid)).Nodup
  sess_len_on     : vs.st.inner.fg.base.sessions.length ≤ mOn
  resp_nodup      : (vs.st.inner.fg.base.respSessions.map (·.sid)).Nodup
  resp_len_on     : vs.st.inner.fg.base.respSessions.length ≤ mOn
  usedOpk_len     : vs.st.inner.fg.base.usedRecvOPK.length ≤ mOn
  usedOpk_lt      : ∀ t ∈ vs.st.inner.fg.base.usedRecvOPK,
    t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_opk
  usedNoOpk_len   : vs.st.inner.fg.base.usedRecvNoOPK.length ≤ mOn
  usedNoOpk_lt    : ∀ t ∈ vs.st.inner.fg.base.usedRecvNoOPK,
    t.1 < S.N_id ∧ t.2.1 < S.N_recv ∧ t.2.2 < S.N_no_opk
  seenKyber_len   : vs.st.inner.fg.base.seenKyberBaseKeys.length ≤ mOn
  seenKyber_lt    : ∀ t ∈ vs.st.inner.fg.base.seenKyberBaseKeys, t.1 < S.N_id
  advKeyPows_len  : vs.st.inner.fg.advKeyPows.length ≤ mOn

private theorem avlAllKV_mono {P Q : List UInt8 → FVal → Prop} (hImp : ∀ k v, P k v → Q k v) :
    ∀ {t : AvlTree}, t.AllKV P → t.AllKV Q
  | .empty, _ => trivial
  | .node k v _ _ _, ⟨hp, hl, hr⟩ => ⟨hImp k v hp, avlAllKV_mono hImp hl, avlAllKV_mono hImp hr⟩

theorem SigVMInv.toStruct {S : Setup} {mOn mOff maxB : Nat} {vs : SigVMState S}
    (h : SigVMInv S mOn mOff maxB vs) : SigVMStructInv S mOn mOff vs :=
  ⟨h.shadow, h.roSize, avlAllKV_mono (fun _ _ ⟨c, dk, hv, hc, _⟩ => ⟨c, dk, hv, hc⟩) h.roVal_le,
   h.fgCtr_le, h.fgSess_len, h.prin_nodup, h.prin_lt, h.prin_len_on, h.prin_sig_eq, h.resolved_lt,
   h.spk_nodup, h.spk_lt, h.spk_len_on, h.opk_nodup, h.opk_lt, h.opk_len_on, h.sess_nodup,
   h.sess_len_on, h.resp_nodup, h.resp_len_on, h.usedOpk_len, h.usedOpk_lt, h.usedNoOpk_len,
   h.usedNoOpk_lt, h.seenKyber_len, fun t ht => (h.seenKyber_lt t ht).1, h.advKeyPows_len⟩

theorem SigVMInv.mono {S : Setup} {mOn mOn' mOff mOff' maxB : Nat} {vs : SigVMState S}
    (h : SigVMInv S mOn mOff maxB vs) (hOn : mOn ≤ mOn') (hOff : mOff ≤ mOff') :
    SigVMInv S mOn' mOff' maxB vs :=
  ⟨h.shadow, Nat.le_trans h.roSize hOff, h.roKey_le, h.roVal_le,
   Nat.le_trans h.fgCtr_le (Nat.add_le_add hOff hOn), Nat.le_trans h.fgSess_len hOn, h.fgL_bytes,
   h.prin_nodup, h.prin_lt, Nat.le_trans h.prin_len_on hOn, h.prin_sig_eq, h.prin_bytes,
   h.resolved_lt, h.spk_nodup, h.spk_lt, Nat.le_trans h.spk_len_on hOn, h.spk_bytes,
   h.opk_nodup, h.opk_lt, Nat.le_trans h.opk_len_on hOn, h.opk_bytes, h.sess_nodup,
   Nat.le_trans h.sess_len_on hOn, h.sess_bytes, h.resp_nodup, Nat.le_trans h.resp_len_on hOn,
   h.resp_bytes, Nat.le_trans h.usedOpk_len hOn, h.usedOpk_lt, Nat.le_trans h.usedNoOpk_len hOn,
   h.usedNoOpk_lt, Nat.le_trans h.seenKyber_len hOn, h.seenKyber_lt,
   Nat.le_trans h.advKeyPows_len hOn, h.advKeyPows_bytes, h.targetPk_le, h.forgery_bytes⟩

theorem SigVMStructInv.mono {S : Setup} {mOn mOn' mOff mOff' : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) (hOn : mOn ≤ mOn') (hOff : mOff ≤ mOff') :
    SigVMStructInv S mOn' mOff' vs :=
  ⟨h.shadow, Nat.le_trans h.roSize hOff, h.roVal_form,
   Nat.le_trans h.fgCtr_le (Nat.add_le_add hOff hOn), Nat.le_trans h.fgSess_len hOn,
   h.prin_nodup, h.prin_lt, Nat.le_trans h.prin_len_on hOn, h.prin_sig_eq, h.resolved_lt,
   h.spk_nodup, h.spk_lt, Nat.le_trans h.spk_len_on hOn, h.opk_nodup, h.opk_lt,
   Nat.le_trans h.opk_len_on hOn, h.sess_nodup, Nat.le_trans h.sess_len_on hOn, h.resp_nodup,
   Nat.le_trans h.resp_len_on hOn, Nat.le_trans h.usedOpk_len hOn, h.usedOpk_lt,
   Nat.le_trans h.usedNoOpk_len hOn, h.usedNoOpk_lt, Nat.le_trans h.seenKyber_len hOn,
   h.seenKyber_lt, Nat.le_trans h.advKeyPows_len hOn⟩

/-- Build `SigVMInv` from `SigVMStructInv` plus byte-length bounds only. -/
theorem SigVMInv.ofStruct {S : Setup} {mOn mOff maxB : Nat} {vs : SigVMState S}
    (hS : SigVMStructInv S mOn mOff vs)
    (hRoKey : vs.roTree.AllKV (fun k _ => k.length ≤ maxB))
    (hRoVal : vs.roTree.AllKV (fun _ v => ∃ ctr dk, v = roTreeValToFVal (ctr, dk) ∧
      ctr ≤ vs.fgCtr ∧ dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB))
    (hFgL : ∀ e ∈ vs.st.inner.fg.fgL, fgPatchEntryBytesLe maxB e)
    (hPrin : ∀ e ∈ vs.st.inner.fg.base.principals, e.2.secIKA0.length ≤ maxB ∧ e.2.ikAPk.length ≤ maxB)
    (hSpk : ∀ e ∈ vs.st.inner.fg.base.spkBundles, e.2.spkSk.length ≤ maxB ∧ e.2.spkPk.length ≤ maxB ∧
      e.2.pqspkSk.length ≤ maxB ∧ e.2.pqspkPk.length ≤ maxB)
    (hOpk : ∀ e ∈ vs.st.inner.fg.base.opkEntries, e.2.opkSk.length ≤ maxB ∧ e.2.opkPk.length ≤ maxB)
    (hSess : ∀ s ∈ vs.st.inner.fg.base.sessions, s.peerIkPk.length ≤ maxB ∧ s.peerSpkPk.length ≤ maxB ∧
      (∀ pk, s.peerOpkPk? = some pk → pk.length ≤ maxB) ∧ s.peerPqspkPk.length ≤ maxB ∧
      s.hdr.ikAPk.length ≤ maxB ∧ s.hdr.ekAPk.length ≤ maxB ∧ s.hdr.kemCt.length ≤ maxB ∧
      s.drKeyReal.rootKey.length ≤ maxB ∧ s.drKeyReal.chainKey.length ≤ maxB ∧ s.drKeyReal.pqrKey.length ≤ maxB ∧
      s.drKeyRand.rootKey.length ≤ maxB ∧ s.drKeyRand.chainKey.length ≤ maxB ∧ s.drKeyRand.pqrKey.length ≤ maxB)
    (hResp : ∀ r ∈ vs.st.inner.fg.base.respSessions, r.respIkPk.length ≤ maxB ∧ r.spkPk.length ≤ maxB ∧
      (∀ pk, r.opkPk? = some pk → pk.length ≤ maxB) ∧ r.pqspkPk.length ≤ maxB ∧
      r.hdr.ikAPk.length ≤ maxB ∧ r.hdr.ekAPk.length ≤ maxB ∧ r.hdr.kemCt.length ≤ maxB ∧
      r.drKeyReal.rootKey.length ≤ maxB ∧ r.drKeyReal.chainKey.length ≤ maxB ∧ r.drKeyReal.pqrKey.length ≤ maxB ∧
      r.drKeyRand.rootKey.length ≤ maxB ∧ r.drKeyRand.chainKey.length ≤ maxB ∧ r.drKeyRand.pqrKey.length ≤ maxB)
    (hSeen : ∀ t ∈ vs.st.inner.fg.base.seenKyberBaseKeys, t.1 < S.N_id ∧ t.2.2.2.length ≤ maxB)
    (hAdv : ∀ p ∈ vs.st.inner.fg.advKeyPows, p.1.length ≤ maxB ∧ p.2.length ≤ maxB)
    (hTpk : vs.st.inner.targetPk.length ≤ maxB)
    (hFg : ∀ fg, vs.st.inner.forgery = some fg → fg.1.length ≤ maxB ∧ fg.2.length ≤ maxB) :
    SigVMInv S mOn mOff maxB vs :=
  ⟨hS.shadow, hS.roSize, hRoKey, hRoVal, hS.fgCtr_le, hS.fgSess_len, hFgL,
   hS.prin_nodup, hS.prin_lt, hS.prin_len_on, hS.prin_sig_eq, hPrin, hS.resolved_lt,
   hS.spk_nodup, hS.spk_lt, hS.spk_len_on, hSpk, hS.opk_nodup, hS.opk_lt, hS.opk_len_on, hOpk,
   hS.sess_nodup, hS.sess_len_on, hSess, hS.resp_nodup, hS.resp_len_on, hResp,
   hS.usedOpk_len, hS.usedOpk_lt, hS.usedNoOpk_len, hS.usedNoOpk_lt, hS.seenKyber_len, hSeen,
   hS.advKeyPows_len, hAdv, hTpk, hFg⟩

/-! ### List Length & AVL Height Bounds -/

private theorem nodup_le_card_finset {α : Type} [DecidableEq α] {l : List α} {s : Finset α}
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ s) : l.length ≤ s.card := by
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  rw [← h1]
  exact Finset.card_le_card (fun x hx => hsub x (List.mem_toFinset.mp hx))

private theorem mul_add_inj {a1 b1 a2 b2 M : Nat} (hb1 : b1 < M) (hb2 : b2 < M)
    (h : a1 * M + b1 = a2 * M + b2) : a1 = a2 ∧ b1 = b2 := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le b1) hb1
  have h' : M * a1 + b1 = M * a2 + b2 := by rwa [Nat.mul_comm M a1, Nat.mul_comm M a2]
  have hq : (M * a1 + b1) / M = (M * a2 + b2) / M := congrArg (· / M) h'
  have hr : (M * a1 + b1) % M = (M * a2 + b2) % M := congrArg (· % M) h'
  rw [Nat.mul_add_div hM, Nat.mul_add_div hM, Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2,
      Nat.add_zero, Nat.add_zero] at hq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hr
  exact ⟨hq, hr⟩

theorem SigVMStructInv.prin_len_le_N_id {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.principals.length ≤ S.N_id := by
  have hLen := nodup_le_card_finset (s := Finset.range S.N_id) h.prin_nodup (fun x hx => by
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    exact Finset.mem_range.mpr (h.prin_lt e he))
  rwa [List.length_map, Finset.card_range] at hLen

theorem SigVMStructInv.spk_len_le_N_spk_tot {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.spkBundles.length ≤ S.N_spk_tot := by
  let f : Nat × Nat → Nat := fun p => p.1 * S.N_recv + p.2
  have hnd : (vs.st.inner.fg.base.spkBundles.map (fun e => f e.1)).Nodup := by
    rw [List.nodup_map_iff_inj_on h.spk_nodup.of_map]
    intro a ha b hb hEq
    have ha' := h.spk_lt a ha; have hb' := h.spk_lt b hb
    rcases mul_add_inj ha'.2 hb'.2 hEq with ⟨h1, h2⟩
    exact ((List.nodup_map_iff_inj_on h.spk_nodup.of_map).mp h.spk_nodup) a ha b hb (Prod.ext h1 h2)
  have hLen := nodup_le_card_finset (s := Finset.range S.N_spk_tot) hnd (fun x hx => by
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have he' := h.spk_lt e he
    refine Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left he'.2 _) ?_)
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right S.N_recv he'.1)
  rwa [List.length_map, Finset.card_range] at hLen

theorem SigVMStructInv.opk_len_le_N_opk_tot {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.opkEntries.length ≤ S.N_opk_tot := by
  let f : Nat × Nat × Nat → Nat := fun p => (p.1 * S.N_recv + p.2.1) * S.N_opk + p.2.2
  have hnd : (vs.st.inner.fg.base.opkEntries.map (fun e => f e.1)).Nodup := by
    rw [List.nodup_map_iff_inj_on h.opk_nodup.of_map]
    intro a ha b hb hEq
    have ha' := h.opk_lt a ha; have hb' := h.opk_lt b hb
    rcases mul_add_inj ha'.2.2 hb'.2.2 hEq with ⟨h12, h3⟩
    rcases mul_add_inj ha'.2.1 hb'.2.1 h12 with ⟨h1, h2⟩
    exact ((List.nodup_map_iff_inj_on h.opk_nodup.of_map).mp h.opk_nodup) a ha b hb (Prod.ext h1 (Prod.ext h2 h3))
  have hLen := nodup_le_card_finset (s := Finset.range S.N_opk_tot) hnd (fun x hx => by
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    have he' := h.opk_lt e he
    have h12 : e.1.1 * S.N_recv + e.1.2.1 < S.N_id * S.N_recv :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left he'.2.1 _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ he'.1)
    refine Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left he'.2.2 _) ?_)
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right S.N_opk h12)
  rwa [List.length_map, Finset.card_range] at hLen

private def sidFlatIdx {S : Setup} : SessionId S → Nat
  | .sendOPK u i => u.val * S.N_send_opk + i.val
  | .sendNoOPK u i => S.N_send_opk_tot + (u.val * S.N_send_no_opk + i.val)
  | .recvOPK k j o => S.N_send_tot + ((k.val * S.N_recv + j.val) * S.N_opk + o.val)
  | .recvNoOPK k j l => S.N_send_tot + S.N_opk_tot + ((k.val * S.N_recv + j.val) * S.N_no_opk + l.val)

private theorem mul_add_lt {a A b B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right B ha)

private theorem sidFlatIdx_lt {S : Setup} (sid : SessionId S) : sidFlatIdx sid < S.N_sess_tot := by
  cases sid with
  | sendOPK u i => exact Nat.lt_of_lt_of_le (mul_add_lt u.isLt i.isLt) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  | sendNoOPK u i => exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt u.isLt i.isLt) _) (Nat.le_add_right _ _)
  | recvOPK k j o => exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (mul_add_lt (mul_add_lt k.isLt j.isLt) o.isLt) _) (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  | recvNoOPK k j l =>
      show S.N_send_tot + S.N_opk_tot + _ < S.N_send_tot + (S.N_opk_tot + S.N_no_opk_tot)
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_left (mul_add_lt (mul_add_lt k.isLt j.isLt) l.isLt) _) _

private theorem sidFlatIdx_inj {S : Setup} : Function.Injective (sidFlatIdx (S := S)) := by
  intro a b hEq
  have ne_of : ∀ {x y z : Nat}, x < y → y ≤ z → x ≠ z := fun h1 h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 h2)
  have leR1 : ∀ {x y : Nat}, x ≤ x + y := Nat.le_add_right _ _
  have leR2 : ∀ {x y z : Nat}, x ≤ x + y + z := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have leR3 : ∀ {x y z w : Nat}, x ≤ x + y + z + w := Nat.le_trans leR2 (Nat.le_add_right _ _)
  cases a with
  | sendOPK u1 i1 => cases b with
    | sendOPK u2 i2 => rcases mul_add_inj i1.isLt i2.isLt hEq with ⟨h1, h2⟩; rw [Fin.ext h1, Fin.ext h2]
    | sendNoOPK _ _ => exact absurd hEq (ne_of (mul_add_lt u1.isLt i1.isLt) leR1)
    | recvOPK _ _ _ => exact absurd hEq (ne_of (mul_add_lt u1.isLt i1.isLt) leR2)
    | recvNoOPK _ _ _ => exact absurd hEq (ne_of (mul_add_lt u1.isLt i1.isLt) leR3)
  | sendNoOPK u1 i1 => cases b with
    | sendOPK u2 i2 => exact absurd hEq.symm (ne_of (mul_add_lt u2.isLt i2.isLt) leR1)
    | sendNoOPK u2 i2 => rcases mul_add_inj i1.isLt i2.isLt (Nat.add_left_cancel hEq) with ⟨h1, h2⟩; rw [Fin.ext h1, Fin.ext h2]
    | recvOPK _ _ _ => exact absurd hEq (ne_of (Nat.add_lt_add_left (mul_add_lt u1.isLt i1.isLt) _) leR1)
    | recvNoOPK _ _ _ => exact absurd hEq (ne_of (Nat.add_lt_add_left (mul_add_lt u1.isLt i1.isLt) _) leR2)
  | recvOPK k1 j1 o1 => cases b with
    | sendOPK u2 i2 => exact absurd hEq.symm (ne_of (mul_add_lt u2.isLt i2.isLt) leR2)
    | sendNoOPK u2 i2 => exact absurd hEq.symm (ne_of (Nat.add_lt_add_left (mul_add_lt u2.isLt i2.isLt) _) leR1)
    | recvOPK k2 j2 o2 =>
        rcases mul_add_inj o1.isLt o2.isLt (Nat.add_left_cancel hEq) with ⟨h12, h3⟩
        rcases mul_add_inj j1.isLt j2.isLt h12 with ⟨h1, h2⟩; rw [Fin.ext h1, Fin.ext h2, Fin.ext h3]
    | recvNoOPK _ _ _ => exact absurd hEq (ne_of (Nat.add_lt_add_left (mul_add_lt (mul_add_lt k1.isLt j1.isLt) o1.isLt) _) leR1)
  | recvNoOPK k1 j1 l1 => cases b with
    | sendOPK u2 i2 => exact absurd hEq.symm (ne_of (mul_add_lt u2.isLt i2.isLt) leR3)
    | sendNoOPK u2 i2 => exact absurd hEq.symm (ne_of (Nat.add_lt_add_left (mul_add_lt u2.isLt i2.isLt) _) leR2)
    | recvOPK k2 j2 o2 => exact absurd hEq.symm (ne_of (Nat.add_lt_add_left (mul_add_lt (mul_add_lt k2.isLt j2.isLt) o2.isLt) _) leR1)
    | recvNoOPK k2 j2 l2 =>
        rcases mul_add_inj l1.isLt l2.isLt (Nat.add_left_cancel hEq) with ⟨h12, h3⟩
        rcases mul_add_inj j1.isLt j2.isLt h12 with ⟨h1, h2⟩; rw [Fin.ext h1, Fin.ext h2, Fin.ext h3]

theorem SigVMStructInv.sess_len_le_N_sess_tot {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.sessions.length ≤ S.N_sess_tot := by
  have hnd : ((vs.st.inner.fg.base.sessions.map (·.sid)).map sidFlatIdx).Nodup :=
    h.sess_nodup.map sidFlatIdx_inj
  have hLen := nodup_le_card_finset (s := Finset.range S.N_sess_tot) hnd (fun x hx => by
    rcases List.mem_map.mp hx with ⟨sid, _, rfl⟩
    exact Finset.mem_range.mpr (sidFlatIdx_lt sid))
  rwa [List.length_map, List.length_map, Finset.card_range] at hLen

theorem SigVMStructInv.resp_len_le_N_sess_tot {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.respSessions.length ≤ S.N_sess_tot := by
  have hnd : ((vs.st.inner.fg.base.respSessions.map (·.sid)).map sidFlatIdx).Nodup :=
    h.resp_nodup.map sidFlatIdx_inj
  have hLen := nodup_le_card_finset (s := Finset.range S.N_sess_tot) hnd (fun x hx => by
    rcases List.mem_map.mp hx with ⟨sid, _, rfl⟩
    exact Finset.mem_range.mpr (sidFlatIdx_lt sid))
  rwa [List.length_map, List.length_map, Finset.card_range] at hLen

theorem SigVMStructInv.prin_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.principals.length ≤ S.N_dh :=
  Nat.le_trans h.prin_len_le_N_id (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem SigVMStructInv.spk_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.spkBundles.length ≤ S.N_dh :=
  Nat.le_trans h.spk_len_le_N_spk_tot (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem SigVMStructInv.opk_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) : vs.st.inner.fg.base.opkEntries.length ≤ S.N_dh :=
  Nat.le_trans h.opk_len_le_N_opk_tot (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

theorem SigVMStructInv.sess_len_le_N_dh {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs)
    (hSend : ∀ s ∈ vs.st.inner.fg.base.sessions,
      match s.sid with | .sendOPK _ _ | .sendNoOPK _ _ => True | _ => False) :
    vs.st.inner.fg.base.sessions.length ≤ S.N_dh := by
  have hnd : ((vs.st.inner.fg.base.sessions.map (·.sid)).map sidFlatIdx).Nodup :=
    h.sess_nodup.map sidFlatIdx_inj
  have hLen := nodup_le_card_finset (s := Finset.range S.N_send_tot) hnd (fun x hx => by
    rcases List.mem_map.mp hx with ⟨sid, hsid, rfl⟩
    rcases List.mem_map.mp hsid with ⟨s, hs, rfl⟩
    have hSnd := hSend s hs
    cases hSid : s.sid with
    | sendOPK u i =>
        have h1 : u.val * S.N_send_opk + i.val < S.N_send_opk_tot :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ u.isLt)
        exact Finset.mem_range.mpr (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
    | sendNoOPK u i =>
        have h1 : u.val * S.N_send_no_opk + i.val < S.N_send_no_opk_tot :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ u.isLt)
        exact Finset.mem_range.mpr (Nat.add_lt_add_left h1 _)
    | recvOPK _ _ _ => rw [hSid] at hSnd; exact False.elim hSnd
    | recvNoOPK _ _ _ => rw [hSid] at hSnd; exact False.elim hSnd)
  rw [List.length_map, List.length_map, Finset.card_range] at hLen
  exact Nat.le_trans hLen (Nat.le_add_left _ _)

private theorem log2_mono_nat {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

theorem SigVMStructInv.roHeight_le {S : Setup} {mOn mOff : Nat} {vs : SigVMState S}
    (h : SigVMStructInv S mOn mOff vs) :
    vs.roTree.height ≤ 2 * Nat.log2 (mOff + mOn + 1) + 1 :=
  Nat.le_trans (AvlTree.height_bound h.shadow.roTree_wf)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (log2_mono_nat (Nat.add_le_add_right (Nat.le_trans h.roSize (Nat.le_add_right mOff mOn)) 1))) 1)

theorem SigVMInv.roHeight_le {S : Setup} {mOn mOff maxB : Nat} {vs : SigVMState S}
    (h : SigVMInv S mOn mOff maxB vs) :
    vs.roTree.height ≤ 2 * Nat.log2 (mOff + mOn + 1) + 1 :=
  h.toStruct.roHeight_le

/-! ### `FVal.fitsW` Preservation for `sigVMStateToFVal` -/

private theorem fits_of_le_pow32 {w n : Nat} (hw : 64 ≤ w) (hn : n ≤ 2 ^ 32) : Fits w n :=
  Nat.lt_of_le_of_lt hn (Nat.lt_of_lt_of_le (Nat.lt_of_sub_ne_zero (by decide : 2 ^ 64 - 2 ^ 32 ≠ 0))
    (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hw))

private theorem fits_of_le_maxB {w maxB n : Nat} (hB : Fits w maxB) (hn : n ≤ maxB) : Fits w n :=
  Nat.lt_of_le_of_lt hn hB

private theorem fits_small {w n : Nat} (hw : 64 ≤ w) (hn : Nat.ble n 100 = true) : Fits w n :=
  fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_ble_eq_true hn) (Nat.le_of_ble_eq_true rfl))

private theorem fitsWList_of_forall {w : Nat} :
    ∀ {xs : List FVal}, (∀ x ∈ xs, x.fitsW w) → FVal.fitsWList w xs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, fitsWList_of_forall (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem avl_height_le_size : ∀ (t : AvlTree), t.wf → t.height ≤ t.size
  | .empty, _ => Nat.le_refl 0
  | .node _ _ h l r, hwf => by
      have hl := avl_height_le_size l hwf.1
      have hr := avl_height_le_size r hwf.2.1
      have hEq : h = 1 + max l.height r.height := hwf.2.2.2.2.1
      simp only [AvlTree.height, AvlTree.size, hEq]
      rw [Nat.add_assoc 1 l.size r.size]
      exact Nat.add_le_add_left (Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_add_right _ _),
        Nat.le_trans hr (Nat.le_add_left _ _)⟩) 1

private theorem avlTree_toFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB)
    {fgCtr : Nat} (hCtr : Fits w fgCtr) :
    ∀ {t : AvlTree}, t.wf → Fits w t.size →
      t.AllKV (fun k _ => k.length ≤ maxB) →
      t.AllKV (fun _ v => ∃ ctr dk, v = roTreeValToFVal (ctr, dk) ∧
        ctr ≤ fgCtr ∧ dk.rootKey.length ≤ maxB ∧ dk.chainKey.length ≤ maxB ∧ dk.pqrKey.length ≤ maxB) →
      t.toFVal.fitsW w
  | .empty, _, _, _, _ => ⟨fits_small hw rfl, trivial⟩
  | .node k v h l r, hwf, hSz, hK, hV => by
      have hSz1 : 1 + l.size + r.size < 2 ^ w := hSz
      have hSzL : Fits w l.size :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left l.size 1) (Nat.le_add_right _ r.size)) hSz1
      have hSzR : Fits w r.size :=
        Nat.lt_of_le_of_lt (Nat.le_add_left r.size (1 + l.size)) hSz1
      have hHF : Fits w h :=
        Nat.lt_of_le_of_lt (avl_height_le_size (.node k v h l r) hwf) hSz
      rcases hV.1 with ⟨ctr, dk, rfl, hCle, h1, h2, h3⟩
      have hVF : (roTreeValToFVal (ctr, dk)).fitsW w :=
        ⟨fits_small hw rfl, Nat.lt_of_le_of_lt hCle hCtr, drKeyToFVal_fitsW hw hB h1 h2 h3, trivial⟩
      exact ⟨fits_small hw rfl, fits_small hw rfl,
        fits_of_le_maxB hB hK.1, hVF, hHF,
        avlTree_toFVal_fitsW hw hB hCtr hwf.1 hSzL hK.2.1 hV.2.1,
        avlTree_toFVal_fitsW hw hB hCtr hwf.2.1 hSzR hK.2.2 hV.2.2, trivial⟩

theorem fgPoSToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB)
    {p : FgPoS} (hp : fgPoSBytesLe maxB p) : (fgPoSToFVal p).fitsW w := by
  cases p with
  | secret z c => exact ⟨fits_small hw rfl, fits_small hw rfl, fits_of_le_maxB hB hp.2, trivial, trivial⟩
  | pair p1 p2 w1 w2 =>
      exact ⟨fits_small hw rfl, fits_small hw rfl, fits_of_le_maxB hB hp.1,
        fits_of_le_maxB hB hp.2.1, fits_of_le_maxB hB hp.2.2.2.1,
        fits_of_le_maxB hB hp.2.2.2.2.2, trivial⟩

theorem fgPatchEntryToFVal_fitsW {w maxB : Nat} (hw : 64 ≤ w) (hB : Fits w maxB)
    {e : FgPatchEntry} (he : fgPatchEntryBytesLe maxB e) : (fgPatchEntryToFVal e).fitsW w := by
  refine ⟨fits_small hw rfl, fgPoSToFVal_fitsW hw hB he.1, fgPoSToFVal_fitsW hw hB he.2.1,
    fgPoSToFVal_fitsW hw hB he.2.2.1, ?_, fits_of_le_maxB hB he.2.2.2.2.2.1,
    drKeyToFVal_fitsW hw hB he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2, trivial⟩
  cases h4 : e.pos4? with
  | none => exact ⟨fits_small hw rfl, trivial⟩
  | some p4 => exact ⟨fits_small hw rfl, fgPoSToFVal_fitsW hw hB (he.2.2.2.1 p4 h4)⟩

theorem sigVMStateToFVal_fitsW {S : Setup} {mOn mOff maxB w : Nat} {vs : SigVMState S}
    (hw : 64 ≤ w) (hS : SetupFits32 S) (hB : Fits w maxB)
    (hM : Fits w (mOn + mOff + 1)) (hSB : Fits w vs.st.inner.signBudget)
    (hInv : SigVMInv S mOn mOff maxB vs) :
    (sigVMStateToFVal vs).fitsW w := by
  have hCtrFit : Fits w vs.fgCtr :=
    Nat.lt_of_le_of_lt (Nat.le_trans hInv.fgCtr_le (by rw [Nat.add_comm]; exact Nat.le_succ _)) hM
  have hRoFit : Fits w vs.roTree.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans hInv.roSize (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))) hM
  refine ⟨fits_small hw rfl, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    avlTree_toFVal_fitsW hw hB hCtrFit hInv.shadow.roTree_wf hRoFit hInv.roKey_le hInv.roVal_le,
    ?_, ?_, ?_, ?_, hCtrFit,
    Nat.lt_of_le_of_lt (Nat.le_trans hInv.prin_len_on (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))) hM,
    ?_, fits_of_le_maxB hB hInv.targetPk_le, hSB, ?_, trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
      exact ⟨fits_small hw rfl, fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.prin_lt e he)) hS.1),
        fits_of_le_maxB hB (hInv.prin_bytes e he).1, fits_of_le_maxB hB (hInv.prin_bytes e he).2, trivial, trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
      exact ⟨fits_small hw rfl, fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.spk_lt e he).1) hS.1),
        fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.spk_lt e he).2) hS.2.1),
        fits_of_le_maxB hB (hInv.spk_bytes e he).1, fits_of_le_maxB hB (hInv.spk_bytes e he).2.1,
        fits_of_le_maxB hB (hInv.spk_bytes e he).2.2.1, fits_of_le_maxB hB (hInv.spk_bytes e he).2.2.2, trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
      exact ⟨fits_small hw rfl, fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.opk_lt e he).1) hS.1),
        fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.opk_lt e he).2.1) hS.2.1),
        fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.opk_lt e he).2.2) hS.2.2.1),
        fits_of_le_maxB hB (hInv.opk_bytes e he).1, fits_of_le_maxB hB (hInv.opk_bytes e he).2, trivial, trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨s, hs, rfl⟩
      have hb := hInv.sess_bytes s hs
      refine ⟨fits_small hw rfl, sessionIdToFVal_fitsW hw hS s.sid, fits_of_le_maxB hB hb.1,
        fits_of_le_maxB hB hb.2.1, ?_, fits_of_le_maxB hB hb.2.2.2.1, fits_of_le_maxB hB hb.2.2.2.2.1,
        fits_of_le_maxB hB hb.2.2.2.2.2.1, fits_of_le_maxB hB hb.2.2.2.2.2.2.1, trivial,
        drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1,
        drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2,
        trivial, trivial, trivial⟩
      cases ho : s.peerOpkPk? with
      | none => exact ⟨fits_small hw rfl, trivial⟩
      | some pk => exact ⟨fits_small hw rfl, fits_of_le_maxB hB (hb.2.2.1 pk ho)⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨r, hr, rfl⟩
      have hb := hInv.resp_bytes r hr
      refine ⟨fits_small hw rfl, sessionIdToFVal_fitsW hw hS r.sid, fits_of_le_maxB hB hb.1,
        fits_of_le_maxB hB hb.2.1, ?_, fits_of_le_maxB hB hb.2.2.2.1, fits_of_le_maxB hB hb.2.2.2.2.1,
        fits_of_le_maxB hB hb.2.2.2.2.2.1, fits_of_le_maxB hB hb.2.2.2.2.2.2.1, trivial,
        drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1,
        drKeyToFVal_fitsW hw hB hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2.2,
        trivial, trivial, trivial⟩
      cases ho : r.opkPk? with
      | none => exact ⟨fits_small hw rfl, trivial⟩
      | some pk => exact ⟨fits_small hw rfl, fits_of_le_maxB hB (hb.2.2.1 pk ho)⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      exact ⟨fits_small hw rfl, fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.usedOpk_lt t ht).1) hS.1),
        fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.usedOpk_lt t ht).2.1) hS.2.1),
        fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.usedOpk_lt t ht).2.2) hS.2.2.1), trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      exact ⟨fits_small hw rfl, fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.usedNoOpk_lt t ht).1) hS.1),
        fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.usedNoOpk_lt t ht).2.1) hS.2.1),
        fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.usedNoOpk_lt t ht).2.2) hS.2.2.2.1), trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      exact ⟨fits_small hw rfl, fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.seenKyber_lt t ht).1) hS.1),
        fits_of_le_pow32 hw (Nat.le_of_lt t.2.1.toBitVec.isLt),
        fits_of_le_pow32 hw (Nat.le_of_lt t.2.2.1.toBitVec.isLt),
        fits_of_le_maxB hB (hInv.seenKyber_lt t ht).2, trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact fits_of_le_maxB hB (hInv.advKeyPows_bytes p hp).2
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact ⟨fits_small hw rfl, fits_of_le_maxB hB (hInv.advKeyPows_bytes p hp).1,
        fits_of_le_maxB hB (hInv.advKeyPows_bytes p hp).2, trivial⟩
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
      exact fgPatchEntryToFVal_fitsW hw hB (hInv.fgL_bytes e he)
  · exact fitsWList_of_forall fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      exact ⟨fits_small hw rfl, Nat.lt_trans (hInv.shadow.listRel.fgSess_ts_lt p hp) hCtrFit,
        fgPatchEntryToFVal_fitsW hw hB (hInv.fgL_bytes p.2 (hInv.shadow.listRel.fgSess_mem_fgL p hp)), trivial⟩
  · cases hr : vs.st.resolvedPrin? with
    | none => exact ⟨fits_small hw rfl, trivial⟩
    | some u => exact ⟨fits_small hw rfl, fits_of_le_pow32 hw (Nat.le_trans (Nat.le_of_lt (hInv.resolved_lt u hr)) hS.1)⟩
  · cases hfg : vs.st.inner.forgery with
    | none => exact ⟨fits_small hw rfl, trivial⟩
    | some fg => exact ⟨fits_small hw rfl, fits_small hw rfl, fits_of_le_maxB hB (hInv.forgery_bytes fg hfg).1,
        fits_of_le_maxB hB (hInv.forgery_bytes fg hfg).2, trivial⟩

/-! ## 3. `sigFProg` Function Lookups & `SigDdh` Lifting of Shared `Shcr` Helpers -/

theorem sigFProg_get_findSpkByKey (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idFindSpkByKey]? = some findSpkByKeyFn := sigFProg_getElem_tail tO S b (k := 0) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_findOpkByKey (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idFindOpkByKey]? = some findOpkByKeyFn := sigFProg_getElem_tail tO S b (k := 1) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_hasTriple (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idHasTriple]? = some hasTripleFn := sigFProg_getElem_tail tO S b (k := 2) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_hasSeenKyber (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idHasSeenKyber]? = some hasSeenKyberFn := sigFProg_getElem_tail tO S b (k := 3) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_hasBytes (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idHasBytes]? = some hasBytesFn := sigFProg_getElem_tail tO S b (k := 4) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_findHonestPrin (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idFindHonestPrin]? = some findHonestPrinFn := sigFProg_getElem_tail tO S b (k := 5) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_isGameSpk (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idIsGameSpk]? = some isGameSpkFn := sigFProg_getElem_tail tO S b (k := 6) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_isGameOpk (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idIsGameOpk]? = some isGameOpkFn := sigFProg_getElem_tail tO S b (k := 7) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_isAdvReg (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idIsAdvReg]? = some isAdvRegFn := sigFProg_getElem_tail tO S b (k := 8) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_koskBundleOk (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idKoskBundleOk]? = some koskBundleOkFn := sigFProg_getElem_tail tO S b (k := 9) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_sessionPartner (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSessionPartner]? = some sessionPartnerFn := sigFProg_getElem_tail tO S b (k := 10) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_findPartner (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idFindPartner]? = some findPartnerFn := sigFProg_getElem_tail tO S b (k := 11) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_revList (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigRevList]? = some revListFn := sigFProg_getElem_tail tO S b (k := 12) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_sidEq (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigSidEq]? = some sidEqFn := sigFProg_getElem_tail tO S b (k := 13) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_findPrinById (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigFindPrinById]? = some findPrinByIdFn := sigFProg_getElem_tail tO S b (k := 14) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_findSessBySid (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigFindSessBySid]? = some sigFindSessBySidFn := sigFProg_getElem_tail tO S b (k := 15) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_mapCorruptPrin (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigMapCorruptPrin]? = some sigMapCorruptPrinFn := sigFProg_getElem_tail tO S b (k := 16) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_mapConsumeOpk (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigMapConsumeOpk]? = some sigMapConsumeOpkFn := sigFProg_getElem_tail tO S b (k := 17) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_mapMarkSess (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigMapMarkSess]? = some sigMapMarkSessFn := sigFProg_getElem_tail tO S b (k := 18) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_lookupSpkSk (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigLookupSpkSk]? = some sigLookupSpkSkFn := sigFProg_getElem_tail tO S b (k := 19) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_spkMinted (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigSpkMinted]? = some sigSpkMintedFn := sigFProg_getElem_tail tO S b (k := 20) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_mkSecretPos (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigMkSecretPos]? = some sigMkSecretPosFn := sigFProg_getElem_tail tO S b (k := 21) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_mkPairPos (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigMkPairPos]? = some sigMkPairPosFn := sigFProg_getElem_tail tO S b (k := 22) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_computePos (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigComputePos]? = some sigComputePosFn := sigFProg_getElem_tail tO S b (k := 23) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_ddhEq (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigDdhEq]? = some sigDdhEqFn := sigFProg_getElem_tail tO S b (k := 24) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_fgEntryMatches (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigFgEntryMatches]? = some sigFgEntryMatchesFn := sigFProg_getElem_tail tO S b (k := 25) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_fgPatchOnline (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigFgPatchOnline]? = some sigFgPatchOnlineFn := sigFProg_getElem_tail tO S b (k := 26) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_extractForgery (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigExtractForgery]? = some sigExtractForgeryFn := sigFProg_getElem_tail tO S b (k := 27) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleInitPrin (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleInitPrin]? = some (sigHandleInitPrinFn (effTargetOrd tO b)) := sigFProg_getElem_tail tO S b (k := 28) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleCorruptIK (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleCorruptIK]? = some sigHandleCorruptIKFn := sigFProg_getElem_tail tO S b (k := 29) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleGenSPK (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleGenSPK]? = some sigHandleGenSPKFn := sigFProg_getElem_tail tO S b (k := 30) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleGenOPK (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleGenOPK]? = some sigHandleGenOPKFn := sigFProg_getElem_tail tO S b (k := 31) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_initiateFinish (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigInitiateFinish]? = some sigInitiateFinishFn := sigFProg_getElem_tail tO S b (k := 32) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleInitiate (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleInitiate]? = some sigHandleInitiateFn := sigFProg_getElem_tail tO S b (k := 33) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_acceptFinish (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigAcceptFinish]? = some sigAcceptFinishFn := sigFProg_getElem_tail tO S b (k := 34) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleAccept (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleAccept]? = some sigHandleAcceptFn := sigFProg_getElem_tail tO S b (k := 35) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleTestSess (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleTestSess]? = some sigHandleTestSessFn := sigFProg_getElem_tail tO S b (k := 36) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleRevealSess (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleRevealSess]? = some sigHandleRevealSessFn := sigFProg_getElem_tail tO S b (k := 37) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleRegisterKey (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleRegisterKey]? = some sigHandleRegisterKeyFn := sigFProg_getElem_tail tO S b (k := 38) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleRevealSpkSk (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleRevealSpkSk]? = some sigHandleRevealSpkSkFn := sigFProg_getElem_tail tO S b (k := 39) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handleRoQuery (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandleRoQuery]? = some sigHandleRoQueryFn := sigFProg_getElem_tail tO S b (k := 40) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_init (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigInit]? = some (sigInitFn (activeSigBudget S b)) := sigFProg_getElem_tail tO S b (k := 41) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_handle (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigHandle]? = some sigHandleFn := sigFProg_getElem_tail tO S b (k := 42) (Nat.le_of_ble_eq_true rfl)
theorem sigFProg_get_finish (tO : Nat) (S : Setup) (b : QueryBudget) : (sigFProg tO S b)[idSigFinish]? = some sigFinishFn := sigFProg_getElem_tail tO S b (k := 43) (Nat.le_of_ble_eq_true rfl)

theorem primCostBounded_lower {qCost : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
    {cS cB cH : Nat} (hC : PrimCostBounded qCost cS cB cH) :
    PrimCostBounded (fun q a qc ac => { steps := 2, heap := 3 } + qCost q a qc ac) (cS + 2) cB (cH + 3) := by
  intro q a qc ac
  rcases hC q a qc ac with ⟨hs, hb, hq, hh⟩
  have h1 : 1 ≤ qc + ac + 1 := Nat.le_add_left 1 (qc + ac)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 2 + (qCost q a qc ac).steps ≤ (cS + 2) * (qc + ac + 1)
    rw [Nat.add_mul, Nat.add_comm (cS * _)]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 2).symm) (Nat.mul_le_mul_left 2 h1)) hs
  · change 0 + (qCost q a qc ac).bulk ≤ cB * (qc + ac + 1); rw [Nat.zero_add]; exact hb
  · change 0 + (qCost q a qc ac).q ≤ 1; rw [Nat.zero_add]; exact hq
  · change 3 + (qCost q a qc ac).heap ≤ (cH + 3) * (qc + ac + 1)
    rw [Nat.add_mul, Nat.add_comm (cH * _)]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 3).symm) (Nat.mul_le_mul_left 3 h1)) hh

private theorem evalOk_of_eq {ι : Type} {W : OracleSpec ι} {os1 os2 : OracleHandler W}
    {p1 p2 : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {α : Type}
    {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hEq : evalFStmt os1 p1 fuel s env = evalFStmt os2 p2 fuel s env)
    (h : EvalOk os2 p2 fuel s env comp post) :
    EvalOk os1 p1 fuel s env comp post := by
  rcases h with ⟨m, h1, h2, h3⟩; exact ⟨m, h1, h2, by rw [hEq, h3]⟩

private theorem unlift_get_of_ge {baseFnId : Nat} {p : FProg} {i : Nat}
    (hGe : baseFnId + 19 ≤ i) :
    (unliftPrimCryptoProg baseFnId p)[i]? = p[i]? := by
  by_cases hSz : i < Array.size p
  · simp only [unliftPrimCryptoProg, Array.getElem?_ofFn, hSz, ↓reduceDIte, Array.getElem?_eq_getElem hSz]
    split
    · rename_i hg
      have hN : ¬ (i - baseFnId < 19) := Nat.not_lt_of_ge (Nat.le_sub_of_add_le' hGe)
      simp only [hN, ↓reduceDIte]
    · rfl
  · simp only [unliftPrimCryptoProg, Array.getElem?_ofFn, hSz, ↓reduceDIte,
      Array.getElem?_eq_none (Nat.not_lt.mp hSz)]

private def isSharedShcrId (id : Nat) : Prop :=
  id = cryptoBaseId + idPow8Eq ∨ id = idHasBytes ∨ id = idFindHonestPrin ∨
  id = idIsGameSpk ∨ id = idIsGameOpk ∨ id = idIsAdvReg ∨ id = idKoskBundleOk ∨
  id = idSessionPartner ∨ id = idFindPartner

private theorem sharedShcr_closed (tO : Nat) (S : Setup) (b : QueryBudget) :
    ∀ id fn, isSharedShcrId id → (sigFProg tO S b)[id]? = some fn →
      NoOracleStmt fn.body ∧
        StmtCallsIn (fun j => isSharedShcrId j ∨ (cryptoBaseId ≤ j ∧ j < cryptoBaseId + 19)) fn.body := by
  intro id fn hId hL
  rcases hId with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := primSigDdhInstalled_lookup (sigFProg_primSigDdhInstalled tO S b) (i := 24) (Nat.le_of_ble_eq_true rfl)
    change (sigFProg tO S b)[cryptoBaseId + 24]? = some fn at hL
    rw [hL, Option.some.injEq] at h; subst h
    refine ⟨by simp [primSigDdhCryptoFns, pow8EqFn, seqList, NoOracleStmt],
      by simp [primSigDdhCryptoFns, pow8EqFn, seqList, StmtCallsIn, cryptoBaseId, idPrimPow8]⟩
  · rw [sigFProg_get_hasBytes, Option.some.injEq] at hL; subst hL
    exact ⟨by simp [hasBytesFn, seqList, NoOracleStmt], by simp [hasBytesFn, seqList, StmtCallsIn]⟩
  · rw [sigFProg_get_findHonestPrin, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [findHonestPrinFn, seqList, NoOracleStmt],
      by simp [findHonestPrinFn, seqList, StmtCallsIn, isSharedShcrId]⟩
  · rw [sigFProg_get_isGameSpk, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [isGameSpkFn, seqList, NoOracleStmt],
      by simp [isGameSpkFn, seqList, StmtCallsIn, isSharedShcrId]⟩
  · rw [sigFProg_get_isGameOpk, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [isGameOpkFn, seqList, NoOracleStmt],
      by simp [isGameOpkFn, seqList, StmtCallsIn, isSharedShcrId]⟩
  · rw [sigFProg_get_isAdvReg, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [isAdvRegFn, seqList, NoOracleStmt],
      by simp [isAdvRegFn, seqList, StmtCallsIn, isSharedShcrId, cryptoBaseId, idPrimPow8]⟩
  · rw [sigFProg_get_koskBundleOk, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [koskBundleOkFn, seqList, NoOracleStmt],
      by simp [koskBundleOkFn, seqList, StmtCallsIn, isSharedShcrId]⟩
  · rw [sigFProg_get_sessionPartner, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [sessionPartnerFn, seqList, NoOracleStmt],
      by simp [sessionPartnerFn, seqList, StmtCallsIn, isSharedShcrId]⟩
  · rw [sigFProg_get_findPartner, Option.some.injEq] at hL; subst hL
    refine ⟨by simp [findPartnerFn, seqList, NoOracleStmt],
      by simp [findPartnerFn, seqList, StmtCallsIn, isSharedShcrId]⟩

section LiftedShcrHelpers
variable {ι : Type} {W : OracleSpec ι}
  {emitPrim : (q : PrimQuery) → OracleComp (unifSpec + W) (primSpec.Range q)}
  {emitSig : (q : SignalPqxdh.SigQuery) → OracleComp (unifSpec + W) Bytes}
  {emitDdh : (q : SignalPqxdh.DdhQuery) → OracleComp (unifSpec + W) Bool}
  {oracleSem : OracleHandler W}
  {qCostPrim : (q : PrimQuery) → primSpec.Range q → Nat → Nat → FCost}
  {qCostSig : (q : SignalPqxdh.SigQuery) → Bytes → Nat → Nat → FCost}
  {qCostDdh : (q : SignalPqxdh.DdhQuery) → Bool → Nat → Nat → FCost}
  {cS cB cH : Nat}

theorem eval_pow8Eq_sigDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (a x : Bytes) :
    EvalOk oracleSem (sigFProg tO S b) fuel (pow8EqFn cryptoBaseId).body
      (mkCalleeEnv [.bytes a, .bytes x]) (FunVM.Lib.Crypto.pow8EqSpec emitPrim a x)
      (fun eq e' c => e' 0 = .bool eq ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → a.length ≤ maxB → x.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB + maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB)) :=
  evalOk_of_eq (eval_pow8EqFn_sigDdh (sigFProg_primSigDdhInstalled tO S b) fuel a x)
    (eval_pow8Eq_ok (handlesPrimOracle_lower hO) (primCostBounded_lower hC)
      (cryptoInstalled_unliftPrimCryptoProg (sigFProg_primSigDdhInstalled tO S b)) hFuel a x)

theorem eval_sampleKemKeyGen_sigDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    {fuel : Nat} (hFuel : 1 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel (sampleKemKeyGenFn cryptoBaseId).body
      (mkCalleeEnv []) (sampleKemKeyGenSpec emitPrim)
      (fun kp e' c => e' 0 = bytesPairToFVal kp ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB →
          kp.1.length ≤ 2 ^ 14 ∧ kp.2.length ≤ 2 ^ 14 ∧
          c.steps ≤ primUnitStep (cS + 2) maxB + 64 ∧
          c.bulk ≤ primUnitBulk cB maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB + 64)) :=
  evalOk_of_eq (eval_sampleKemKeyGenFn_sigDdh (sigFProg_primSigDdhInstalled tO S b) fuel)
    (eval_sampleKemKeyGen_ok (handlesPrimOracle_lower hO) (primCostBounded_lower hC)
      (cryptoInstalled_unliftPrimCryptoProg (sigFProg_primSigDdhInstalled tO S b)) hFuel)

theorem eval_checkBundleSigs_sigDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    {fuel : Nat} (hFuel : 1 ≤ fuel) (sigPkB spkB spkSig pqspkB pqspkSig : Bytes) :
    EvalOk oracleSem (sigFProg tO S b) fuel (checkBundleSigsFn cryptoBaseId).body
      (mkCalleeEnv [.bytes sigPkB, .bytes spkB, .bytes spkSig, .bytes pqspkB, .bytes pqspkSig])
      (checkBundleSigsSpec emitPrim sigPkB spkB spkSig pqspkB pqspkSig)
      (fun ok e' c => e' 0 = .bool ok ∧ c.q ≤ 2 ∧
        (∀ {maxB : Nat}, 2 ^ 17 ≤ maxB → sigPkB.length ≤ maxB → spkB.length ≤ maxB →
          spkSig.length ≤ maxB → pqspkB.length ≤ maxB → pqspkSig.length ≤ maxB →
          c.steps ≤ 2 * primUnitStep (cS + 2) maxB ∧
          c.bulk ≤ 2 * primUnitBulk cB maxB + 2 * maxB ∧
          c.heap ≤ 2 * primUnitHeap (cH + 3) maxB + 2 * maxB)) :=
  evalOk_of_eq
    (eval_checkBundleSigsFn_sigDdh (sigFProg_primSigDdhInstalled tO S b) fuel sigPkB spkB spkSig pqspkB pqspkSig)
    (eval_checkBundleSigs_ok (handlesPrimOracle_lower hO) (primCostBounded_lower hC)
      (cryptoInstalled_unliftPrimCryptoProg (sigFProg_primSigDdhInstalled tO S b))
      hFuel sigPkB spkB spkSig pqspkB pqspkSig)

theorem eval_findHonestPrin_sigDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    (ps : List (Nat × PrincipalEntry)) (ikB : Bytes) {fuel : Nat} (hFuel : ps.length + 2 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel findHonestPrinFn.body
      (mkCalleeEnv [.list (ps.map fun e => prinEntryToFVal e.1 e.2), .bytes ikB])
      (findHonestPrinSpec emitPrim ps ikB)
      (fun res e' c => e' 0 = optToFVal (fun e => prinEntryToFVal e.1 e.2) res ∧
        (∀ e, res = some e → e ∈ ps) ∧ c.q ≤ 2 * ps.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → ikB.length ≤ maxB →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          c.steps ≤ ps.length * (2 * primUnitStep (cS + 2) maxB + 20) + 12 ∧
          c.bulk ≤ ps.length * (2 * primUnitBulk cB maxB + maxB) ∧
          c.heap ≤ ps.length * (2 * primUnitHeap (cH + 3) maxB + 20) + 12)) :=
  evalOk_of_eq
    (evalFStmt_primSigDdh_eq_unlift oracleSem (sigFProg_primSigDdhInstalled tO S b)
      isSharedShcrId (sharedShcr_closed tO S b) fuel findHonestPrinFn.body
      (by simp [findHonestPrinFn, seqList, NoOracleStmt])
      (by simp [findHonestPrinFn, seqList, StmtCallsIn, isSharedShcrId]) _)
    (eval_findHonestPrinFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC)
      (cryptoInstalled_unliftPrimCryptoProg (sigFProg_primSigDdhInstalled tO S b)) ps ikB hFuel)

theorem eval_isAdvReg_sigDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    (advKeys : List (Bytes × Bytes)) (pk : Bytes) {fuel : Nat} (hFuel : advKeys.length + 1 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel isAdvRegFn.body
      (mkCalleeEnv [.list (advKeys.map fun x => .bytes x.1), .bytes pk])
      (isAdvRegSpec emitPrim advKeys pk)
      (fun ok e' c => e' 0 = .bool ok ∧ c.q ≤ 1 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → pk.length ≤ maxB →
          c.steps ≤ primUnitStep (cS + 2) maxB + 10 * advKeys.length + 20 ∧
          c.bulk ≤ primUnitBulk cB maxB + advKeys.length * maxB ∧
          c.heap ≤ primUnitHeap (cH + 3) maxB + 12 * advKeys.length + 20)) :=
  evalOk_of_eq
    (evalFStmt_primSigDdh_eq_unlift oracleSem (sigFProg_primSigDdhInstalled tO S b)
      isSharedShcrId (sharedShcr_closed tO S b) fuel isAdvRegFn.body
      (by simp [isAdvRegFn, seqList, NoOracleStmt])
      (by simp [isAdvRegFn, seqList, StmtCallsIn, isSharedShcrId, cryptoBaseId, idPrimPow8]) _)
    (eval_isAdvRegFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC)
      (cryptoInstalled_unliftPrimCryptoProg (sigFProg_primSigDdhInstalled tO S b))
      (by rw [unlift_get_of_ge (Nat.le_of_ble_eq_true rfl)]; exact sigFProg_get_hasBytes tO S b)
      advKeys pk hFuel)

theorem eval_koskBundleOk_sigDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    (ps : List (Nat × PrincipalEntry)) (spks : List ((Nat × Nat) × SpkBundleEntry))
    (opks : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) {fuel : Nat}
    (hFuel : max (max ps.length (max spks.length opks.length)) advKeys.length + 3 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel koskBundleOkFn.body
      (mkCalleeEnv [
        .list (ps.map fun e => prinEntryToFVal e.1 e.2),
        .list (spks.map fun e => spkEntryToFVal e.1 e.2),
        .list (opks.map fun e => opkEntryToFVal e.1 e.2),
        .list (advKeys.map fun x => .bytes x.1),
        ShcrProg.preKeyBundleToFVal bundle])
      (koskBundleOkSpec emitPrim ps spks opks advKeys bundle)
      (fun ok e' c => e' 0 = .bool ok ∧
        c.q ≤ 2 * (ps.length + spks.length + opks.length) + 3 ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → bundleBytesLe maxB bundle →
          (∀ e ∈ ps, e.2.ikAPk.length ≤ maxB) →
          (∀ e ∈ spks, e.2.spkPk.length ≤ maxB) →
          (∀ e ∈ opks, e.2.opkPk.length ≤ maxB) →
          c.steps ≤ (ps.length + spks.length + opks.length) * (2 * primUnitStep (cS + 2) maxB + 20) +
            3 * primUnitStep (cS + 2) maxB + 30 * advKeys.length + 160 ∧
          c.bulk ≤ (ps.length + spks.length + opks.length) * (2 * primUnitBulk cB maxB + maxB) +
            3 * primUnitBulk cB maxB + 3 * advKeys.length * maxB ∧
          c.heap ≤ (ps.length + spks.length + opks.length) * (2 * primUnitHeap (cH + 3) maxB + 20) +
            3 * primUnitHeap (cH + 3) maxB + 36 * advKeys.length + 160)) :=
  evalOk_of_eq
    (evalFStmt_primSigDdh_eq_unlift oracleSem (sigFProg_primSigDdhInstalled tO S b)
      isSharedShcrId (sharedShcr_closed tO S b) fuel koskBundleOkFn.body
      (by simp [koskBundleOkFn, seqList, NoOracleStmt])
      (by simp [koskBundleOkFn, seqList, StmtCallsIn, isSharedShcrId]) _)
    (eval_koskBundleOkFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC)
      (cryptoInstalled_unliftPrimCryptoProg (sigFProg_primSigDdhInstalled tO S b))
      (by rw [unlift_get_of_ge (Nat.le_of_ble_eq_true rfl)]; exact sigFProg_get_hasBytes tO S b)
      (by rw [unlift_get_of_ge (Nat.le_of_ble_eq_true rfl)]; exact sigFProg_get_findHonestPrin tO S b)
      (by rw [unlift_get_of_ge (Nat.le_of_ble_eq_true rfl)]; exact sigFProg_get_isGameSpk tO S b)
      (by rw [unlift_get_of_ge (Nat.le_of_ble_eq_true rfl)]; exact sigFProg_get_isGameOpk tO S b)
      (by rw [unlift_get_of_ge (Nat.le_of_ble_eq_true rfl)]; exact sigFProg_get_isAdvReg tO S b)
      ps spks opks advKeys bundle hFuel)

theorem eval_findPartner_sigDdh
    (hO : HandlesSigDdhOracle emitPrim emitSig emitDdh oracleSem qCostPrim qCostSig qCostDdh)
    (hC : PrimCostBounded qCostPrim cS cB cH) (tO : Nat) (S : Setup) (b : QueryBudget)
    {α : Type} (enc : α → FVal) (pfOf : α → PartnerFields)
    (hEnc : ∀ x, HasPartnerFields (enc x) (pfOf x))
    (xs : List α) {vT : FVal} {target : PartnerFields} (hT : HasPartnerFields vT target)
    {fuel : Nat} (hFuel : xs.length + 3 ≤ fuel) :
    EvalOk oracleSem (sigFProg tO S b) fuel findPartnerFn.body
      (mkCalleeEnv [.list (xs.map enc), vT])
      (findPartnerSpec emitPrim pfOf xs target)
      (fun res e' c => e' 0 = optToFVal enc res ∧ (∀ x, res = some x → x ∈ xs) ∧
        c.q ≤ 8 * xs.length ∧
        (∀ {maxB : Nat}, EmitShort emitPrim → 2 ^ 17 ≤ maxB → target.bytesLe maxB →
          (∀ x ∈ xs, (pfOf x).bytesLe maxB) →
          c.steps ≤ xs.length * (8 * primUnitStep (cS + 2) maxB + 95) + 12 ∧
          c.bulk ≤ xs.length * (8 * primUnitBulk cB maxB + 7 * maxB) ∧
          c.heap ≤ xs.length * (8 * primUnitHeap (cH + 3) maxB + 95) + 12)) :=
  evalOk_of_eq
    (evalFStmt_primSigDdh_eq_unlift oracleSem (sigFProg_primSigDdhInstalled tO S b)
      isSharedShcrId (sharedShcr_closed tO S b) fuel findPartnerFn.body
      (by simp [findPartnerFn, seqList, NoOracleStmt])
      (by simp [findPartnerFn, seqList, StmtCallsIn, isSharedShcrId]) _)
    (eval_findPartnerFn (handlesPrimOracle_lower hO) (primCostBounded_lower hC)
      (cryptoInstalled_unliftPrimCryptoProg (sigFProg_primSigDdhInstalled tO S b))
      (by rw [unlift_get_of_ge (Nat.le_of_ble_eq_true rfl)]; exact sigFProg_get_sessionPartner tO S b)
      enc pfOf hEnc xs hT hFuel)

end LiftedShcrHelpers

/-! ## 4. Reflected Pure-Block Evaluator (`RegMap`, `runPrefix`, `runBlock`), `LinExpr`, & `CostLe` -/

abbrev RegMap := List (FunVM.Syntax.FVar × FVal)

@[expose] def rmGet : RegMap → FunVM.Syntax.FVar → Option FVal
  | [], _ => none
  | (k, v) :: rest, r => if k == r then some v else rmGet rest r

@[expose] def rmSet (m : RegMap) (r : FunVM.Syntax.FVar) (v : FVal) : RegMap := (r, v) :: m

@[expose] def rmGetList (m : RegMap) : List FunVM.Syntax.FVar → Option (List FVal)
  | [] => some []
  | r :: rs => match rmGet m r, rmGetList m rs with
      | some v, some vs => some (v :: vs) | _, _ => none

@[expose] def rmDisj : RegMap → RegMap → Bool
  | [], _ => true
  | (r, _) :: rest, m2 => (rmGet m2 r).isNone && rmDisj rest m2

@[expose] def mkRegMapAux (i : Nat) : List FVal → RegMap
  | [] => []
  | v :: vs => (i, v) :: mkRegMapAux (i + 1) vs

@[expose] def mkRegMap (vs : List FVal) : RegMap := mkRegMapAux 0 vs

@[expose] def EnvAgrees (env : FEnv) (m : RegMap) : Prop :=
  ∀ r v, rmGet m r = some v → env r = v

private theorem rmGet_rmSet_self (m : RegMap) (d : FunVM.Syntax.FVar) (v : FVal) :
    rmGet (rmSet m d v) d = some v := by simp [rmSet, rmGet]

private theorem rmGet_rmSet_ne (m : RegMap) {d r : FunVM.Syntax.FVar} (hNe : r ≠ d) (v : FVal) :
    rmGet (rmSet m d v) r = rmGet m r := by simp [rmSet, rmGet, beq_eq_false_iff_ne.mpr hNe.symm]

private theorem rmGet_rmSet_eq_none {m : RegMap} {d r : FunVM.Syntax.FVar} {v : FVal}
    (h : rmGet (rmSet m d v) r = none) : r ≠ d ∧ rmGet m r = none := by
  have hNe : r ≠ d := fun he => by subst he; rw [rmGet_rmSet_self] at h; cases h
  exact ⟨hNe, by rwa [rmGet_rmSet_ne m hNe v] at h⟩

theorem EnvAgrees.get {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (r : FunVM.Syntax.FVar) {v : FVal} (hr : rmGet m r = some v) : env r = v := hA r v hr

theorem EnvAgrees.nil {env : FEnv} : EnvAgrees env [] := fun _ _ h => by cases h

theorem EnvAgrees.cons {env : FEnv} {m : RegMap} {r : FunVM.Syntax.FVar} {v : FVal}
    (hr : env r = v) (hA : EnvAgrees env m) : EnvAgrees env ((r, v) :: m) := fun r' v' h => by
  dsimp only [rmGet] at h
  cases hk : (r == r') <;> simp only [hk, ↓reduceIte] at h
  · exact hA r' v' h
  · rw [Option.some.injEq] at h; rw [← beq_iff_eq.mp hk, ← h, hr]

theorem EnvAgrees.add {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    {r : FunVM.Syntax.FVar} {v : FVal} (hr : env r = v) : EnvAgrees env ((r, v) :: m) :=
  EnvAgrees.cons hr hA

theorem EnvAgrees.update {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (d : FunVM.Syntax.FVar) (v : FVal) : EnvAgrees (Function.update env d v) (rmSet m d v) := fun r w h => by
  by_cases hEq : r = d
  · subst hEq; rw [rmGet_rmSet_self, Option.some.injEq] at h; rw [Function.update_self, h]
  · rw [rmGet_rmSet_ne m hEq v] at h; rw [Function.update_of_ne hEq, hA r w h]

theorem EnvAgrees.rebind {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (d : FunVM.Syntax.FVar) (v : FVal) (hd : env d = v) : EnvAgrees env (rmSet m d v) := fun r w h => by
  by_cases hEq : r = d
  · subst hEq; rw [rmGet_rmSet_self, Option.some.injEq] at h; rw [← h, hd]
  · rw [rmGet_rmSet_ne m hEq v] at h; exact hA r w h

theorem EnvAgrees.rebind_bool {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (d : FunVM.Syntax.FVar) {b1 b2 : Bool} (hr : rmGet m d = some (.bool b1)) (hb : b1 = b2) :
    EnvAgrees env (rmSet m d (.bool b2)) := hA.rebind d (.bool b2) (hb ▸ hA d _ hr)

private theorem rmGet_append (m1 m2 : RegMap) (r : FunVM.Syntax.FVar) :
    rmGet (m1 ++ m2) r = match rmGet m1 r with | some v => some v | none => rmGet m2 r := by
  induction m1 with
  | nil => rfl
  | cons p rest ih =>
    dsimp only [List.cons_append, rmGet]
    cases (p.1 == r) <;> simp [ih]

theorem EnvAgrees.merge {env : FEnv} {m1 m2 : RegMap} (h1 : EnvAgrees env m1) (h2 : EnvAgrees env m2) :
    EnvAgrees env (m1 ++ m2) := fun r v h => by
  rw [rmGet_append] at h
  cases hm : rmGet m1 r with
  | some w => rw [hm, Option.some.injEq] at h; rw [← h]; exact h1 r w hm
  | none => rw [hm] at h; exact h2 r v h

private theorem rmDisj_none : ∀ {m1 m2 : RegMap}, rmDisj m1 m2 = true →
    ∀ {r v}, rmGet m1 r = some v → rmGet m2 r = none
  | [], _, _, _, _, h => by cases h
  | p :: rest, m2, hD, r, v, hr => by
    simp only [rmDisj, Bool.and_eq_true, Option.isNone_iff_eq_none] at hD
    dsimp only [rmGet] at hr
    cases hk : (p.1 == r) <;> simp only [hk, ↓reduceIte] at hr
    · exact rmDisj_none hD.2 hr
    · rw [← beq_iff_eq.mp hk]; exact hD.1

theorem EnvAgrees.pres {env env' : FEnv} {m m' : RegMap} (hA : EnvAgrees env m)
    (hP : ∀ r, rmGet m' r = none → env' r = env r) (hD : rmDisj m m' = true) : EnvAgrees env' m :=
  fun r v hr => (hP r (rmDisj_none hD hr)).trans (hA r v hr)

private theorem rmGet_mkRegMapAux : ∀ (i : Nat) (vs : List FVal) (r : Nat) (v : FVal),
    rmGet (mkRegMapAux i vs) r = some v → i ≤ r ∧ vs[r - i]? = some v
  | _, [], _, _, h => by cases h
  | i, x :: xs, r, v, h => by
    dsimp only [mkRegMapAux, rmGet] at h
    cases hk : (i == r) <;> simp only [hk, ↓reduceIte] at h
    · rcases rmGet_mkRegMapAux (i + 1) xs r v h with ⟨hle, hget⟩
      have hlt : i < r := hle
      have hsub : r - i = (r - (i + 1)) + 1 := by
        rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)]
      exact ⟨Nat.le_of_lt hlt, by rw [hsub]; exact hget⟩
    · rw [Option.some.injEq] at h; rw [← beq_iff_eq.mp hk, Nat.sub_self]; exact ⟨Nat.le_refl _, by rw [h]; rfl⟩

theorem envAgrees_mkCalleeEnv (vs : List FVal) : EnvAgrees (mkCalleeEnv vs) (mkRegMap vs) := by
  intro r v h; rcases rmGet_mkRegMapAux 0 vs r v h with ⟨_, hg⟩
  simp only [Nat.sub_zero] at hg
  simp only [mkCalleeEnv, List.getD_eq_getElem?_getD, hg, Option.getD_some]

private theorem rmGetList_sound {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) :
    ∀ {rs : List FunVM.Syntax.FVar} {vs : List FVal}, rmGetList m rs = some vs → rs.map env = vs
  | [], _, h => by cases h; rfl
  | r :: rs, _, h => by
    dsimp only [rmGetList] at h
    cases hr : rmGet m r <;> rw [hr] at h
    · cases h
    · cases hrs : rmGetList m rs <;> rw [hrs] at h
      · cases h
      · cases h; simp only [List.map_cons, hA r _ hr, rmGetList_sound hA hrs]

@[expose] def rmBind {α β : Type} : Option α → (α → Option β) → Option β
  | some a, f => f a | none, _ => none

@[expose] def rmBind2 {α β γ : Type} : Option (α × β) → (α → β → Option γ) → Option γ
  | some (a, b), f => f a b | none, _ => none

@[expose] def rmNat (m : RegMap) (r : FunVM.Syntax.FVar) : Option Nat :=
  match rmGet m r with | some (.nat n) => some n | _ => none

@[expose] def rmBool (m : RegMap) (r : FunVM.Syntax.FVar) : Option Bool :=
  match rmGet m r with | some (.bool b) => some b | _ => none

@[expose] def rmBytes (m : RegMap) (r : FunVM.Syntax.FVar) : Option Bytes :=
  match rmGet m r with | some (.bytes bs) => some bs | _ => none

@[expose] def rmTuple (m : RegMap) (r : FunVM.Syntax.FVar) : Option (List FVal) :=
  match rmGet m r with | some (.tuple vs) => some vs | _ => none

@[expose] def rmList (m : RegMap) (r : FunVM.Syntax.FVar) : Option (List FVal) :=
  match rmGet m r with | some (.list xs) => some xs | _ => none

@[expose] def rmTag (m : RegMap) (r : FunVM.Syntax.FVar) : Option (Nat × FVal) :=
  match rmGet m r with | some (.tagged t v) => some (t, v) | _ => none

@[expose] def runBinOp (op : FunVM.Syntax.FBinOp) (a b : Nat) : FVal :=
  match op with | .eq => .bool (a == b) | _ => op.eval a b

@[expose] def runAtom (s : FStmt) (m : RegMap) : Option (RegMap × FCost) :=
  match s with
  | .mov d s => rmBind (rmGet m s) fun v => some (rmSet m d v, { steps := 1 })
  | .constUnit d => some (rmSet m d .unit, { steps := 1, heap := 1 })
  | .constBool d b => some (rmSet m d (.bool b), { steps := 1, heap := 2 })
  | .constNat d n => some (rmSet m d (.nat n), { steps := 1, heap := 2 })
  | .constZeroBytes d lv => rmBind (rmNat m lv) fun n =>
      some (rmSet m d (.bytes (List.replicate n 0)), { steps := n + 1, heap := 2 + n })
  | .constBytesLit d bs => some (rmSet m d (.bytes bs), { steps := bs.length + 1, heap := 2 + bs.length })
  | .natOp d op a b => rmBind (rmNat m a) fun va => rmBind (rmNat m b) fun vb =>
      some (rmSet m d (runBinOp op va vb), { steps := 1, heap := 2 })
  | .boolNot d s => rmBind (rmBool m s) fun b => some (rmSet m d (.bool !b), { steps := 1, heap := 2 })
  | .mkTuple d args => rmBind (rmGetList m args) fun vs =>
      some (rmSet m d (.tuple vs), { steps := args.length + 1, heap := 2 + args.length })
  | .getField d s idx => rmBind (rmTuple m s) fun vs => rmBind vs[idx]? fun v =>
      some (rmSet m d v, { steps := 1 })
  | .setField d s idx val => rmBind (rmTuple m s) fun vs => rmBind (rmGet m val) fun v =>
      if idx < vs.length then some (rmSet m d (.tuple (vs.set idx v)), { steps := 1, bulk := vs.length, heap := 2 + vs.length }) else none
  | .mkTag d t p => rmBind (rmGet m p) fun v => some (rmSet m d (.tagged t v), { steps := 1, heap := 3 })
  | .getTag d s => rmBind (rmTag m s) fun tv => some (rmSet m d (.nat tv.1), { steps := 1, heap := 2 })
  | .getPay d s => rmBind (rmTag m s) fun tv => some (rmSet m d tv.2, { steps := 1 })
  | .mkNil d => some (rmSet m d (.list []), { steps := 1 })
  | .mkCons d hd tl => rmBind (rmGet m hd) fun vh => rmBind (rmList m tl) fun xs =>
      some (rmSet m d (.list (vh :: xs)), { steps := 1, heap := 3 })
  | .isNil d s => rmBind (rmList m s) fun xs => some (rmSet m d (.bool xs.isEmpty), { steps := 1, heap := 2 })
  | .head d s => rmBind (rmList m s) fun xs => match xs with | x :: _ => some (rmSet m d x, { steps := 1 }) | [] => none
  | .tail d s => rmBind (rmList m s) fun xs => match xs with | _ :: rest => some (rmSet m d (.list rest), { steps := 1 }) | [] => none
  | .bytesLen d s => rmBind (rmBytes m s) fun bs => some (rmSet m d (.nat bs.length), { steps := 1, heap := 2 })
  | .bytesEq d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      some (rmSet m d (.bool (ba == bb)), { steps := 1, bulk := min ba.length bb.length, heap := 2 })
  | .bytesLt d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      some (rmSet m d (.bool (FunVM.Syntax.bytesLtBool ba bb)), { steps := 1, bulk := min ba.length bb.length, heap := 2 })
  | .bytesConcat d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      some (rmSet m d (.bytes (ba ++ bb)), { steps := 1, bulk := ba.length + bb.length, heap := 2 + ba.length + bb.length })
  | .bytesSlice d s off len => rmBind (rmBytes m s) fun bs => rmBind (rmNat m off) fun o => rmBind (rmNat m len) fun l =>
      if o + l ≤ bs.length then some (rmSet m d (.bytes ((bs.drop o).take l)), { steps := 1, bulk := l, heap := 2 + l }) else none
  | .bytesXor d a b => rmBind (rmBytes m a) fun ba => rmBind (rmBytes m b) fun bb =>
      if ba.length = bb.length then some (rmSet m d (.bytes (List.zipWith (· ^^^ ·) ba bb)), { steps := ba.length + 1, heap := 2 + ba.length }) else none
  | .bytesAt d s idx => rmBind (rmBytes m s) fun bs => rmBind (rmNat m idx) fun i => rmBind bs[i]? fun b =>
      some (rmSet m d (.nat b.toNat), { steps := 1, heap := 2 })
  | .bytesOfByte d bv => rmBind (rmNat m bv) fun b =>
      if b < 256 then some (rmSet m d (.bytes [UInt8.ofNat b]), { steps := 1, heap := 3 }) else none
  | _ => none

@[expose] def runBlock : FStmt → RegMap → Option (RegMap × FCost)
  | .skip, m => some (m, {})
  | .seq s1 s2, m => rmBind2 (runBlock s1 m) fun m1 c1 => rmBind2 (runBlock s2 m1) fun m2 c2 => some (m2, c1 + c2)
  | .ifTrue cond sT sE, m => rmBind (rmBool m cond) fun b =>
      if b then rmBind2 (runBlock sT m) fun m' c => some (m', { steps := 1 } + c)
      else rmBind2 (runBlock sE m) fun m' c => some (m', { steps := 1 } + c)
  | s, m => runAtom s m

@[expose] def runPrefix : Nat → FStmt → RegMap → FCost → Option (FStmt × RegMap × FCost)
  | 0, s, m, c => some (s, m, c)
  | n + 1, .seq s1 s2, m, c => rmBind2 (runBlock s1 m) fun m1 c1 => runPrefix n s2 m1 (c + c1)
  | _ + 1, _, _, _ => none

private theorem rmBind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : rmBind o f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with | none => cases h | some a => exact ⟨a, rfl, h⟩

private theorem rmBind2_eq_some {α β γ : Type} {o : Option (α × β)} {f : α → β → Option γ} {g : γ}
    (h : rmBind2 o f = some g) : ∃ a b, o = some (a, b) ∧ f a b = some g := by
  cases o with | none => cases h | some p => exact ⟨p.1, p.2, rfl, h⟩

private theorem rmNat_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r n} (h : rmNat m r = some n) : env r = .nat n := by
  dsimp only [rmNat] at h; split at h <;> cases h; exact hA _ _ ‹_›
private theorem rmBool_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r b} (h : rmBool m r = some b) : env r = .bool b := by
  dsimp only [rmBool] at h; split at h <;> cases h; exact hA _ _ ‹_›
private theorem rmBytes_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r bs} (h : rmBytes m r = some bs) : env r = .bytes bs := by
  dsimp only [rmBytes] at h; split at h <;> cases h; exact hA _ _ ‹_›
private theorem rmTuple_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r vs} (h : rmTuple m r = some vs) : env r = .tuple vs := by
  dsimp only [rmTuple] at h; split at h <;> cases h; exact hA _ _ ‹_›
private theorem rmList_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r xs} (h : rmList m r = some xs) : env r = .list xs := by
  dsimp only [rmList] at h; split at h <;> cases h; exact hA _ _ ‹_›
private theorem rmTag_eq {env : FEnv} {m : RegMap} (hA : EnvAgrees env m) {r tv} (h : rmTag m r = some tv) : env r = .tagged tv.1 tv.2 := by
  dsimp only [rmTag] at h; split at h <;> cases h; exact hA _ _ ‹_›

private theorem runBinOp_eq (op : FunVM.Syntax.FBinOp) (a b : Nat) : runBinOp op a b = op.eval a b := by
  cases op with
  | eq =>
    dsimp only [runBinOp, FunVM.Syntax.FBinOp.eval]
    cases h : (a == b) with
    | true => rw [decide_eq_true (beq_iff_eq.mp h)]
    | false => rw [decide_eq_false (fun he => by rw [he, beq_self_eq_true] at h; cases h)]
  | _ => rfl

private theorem runAtom_ret {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (d : FunVM.Syntax.FVar) (v : FVal) (c : FCost) {s : FStmt}
    (hE : FunVM.Syntax.evalPureAtom s env = some (Function.update env d v, c)) :
    ∃ env', FunVM.Syntax.evalPureAtom s env = some (env', c) ∧
      EnvAgrees env' (rmSet m d v) ∧ (∀ r, rmGet (rmSet m d v) r = none → env' r = env r) ∧
      (∀ r, rmGet (rmSet m d v) r = none → rmGet m r = none) :=
  ⟨Function.update env d v, hE, hA.update d v,
    fun _ hr => Function.update_of_ne (rmGet_rmSet_eq_none hr).1 _ _,
    fun _ hr => (rmGet_rmSet_eq_none hr).2⟩

private theorem runAtom_sound {s : FStmt} {m m' : RegMap} {c : FCost} {env : FEnv}
    (hA : EnvAgrees env m) (hR : runAtom s m = some (m', c)) :
    ∃ env', FunVM.Syntax.evalPureAtom s env = some (env', c) ∧ EnvAgrees env' m' ∧
      (∀ r, rmGet m' r = none → env' r = env r) ∧ (∀ r, rmGet m' r = none → rmGet m r = none) := by
  cases s with
  | constUnit _ | constBool _ _ | constNat _ _ | constBytesLit _ _ | mkNil _ =>
    cases hR; exact runAtom_ret hA _ _ _ rfl
  | mov d src =>
    rcases rmBind_eq_some hR with ⟨v, hv, hEq⟩; cases hEq
    exact runAtom_ret hA d v _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [hA _ _ hv])
  | mkTag d t p =>
    rcases rmBind_eq_some hR with ⟨v, hv, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [hA _ _ hv])
  | mkTuple d args =>
    rcases rmBind_eq_some hR with ⟨vs, hvs, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmGetList_sound hA hvs])
  | constZeroBytes d lv =>
    rcases rmBind_eq_some hR with ⟨n, hn, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmNat_eq hA hn])
  | boolNot d src =>
    rcases rmBind_eq_some hR with ⟨b, hb, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmBool_eq hA hb])
  | getTag d src =>
    rcases rmBind_eq_some hR with ⟨tv, ht, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmTag_eq hA ht])
  | getPay d src =>
    rcases rmBind_eq_some hR with ⟨tv, ht, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmTag_eq hA ht])
  | isNil d src =>
    rcases rmBind_eq_some hR with ⟨xs, hx, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmList_eq hA hx])
  | head d src =>
    rcases rmBind_eq_some hR with ⟨xs, hx, hEq⟩; cases xs with
    | nil => cases hEq | cons x _ => cases hEq; exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmList_eq hA hx])
  | tail d src =>
    rcases rmBind_eq_some hR with ⟨xs, hx, hEq⟩; cases xs with
    | nil => cases hEq | cons _ _ => cases hEq; exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmList_eq hA hx])
  | bytesLen d src =>
    rcases rmBind_eq_some hR with ⟨bs, hb, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmBytes_eq hA hb])
  | getField d src idx =>
    rcases rmBind_eq_some hR with ⟨vs, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨v, hv, hEq⟩; cases hEq
    exact runAtom_ret hA d v _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmTuple_eq hA h1]; dsimp only; rw [hv]; rfl)
  | setField d src idx val =>
    rcases rmBind_eq_some hR with ⟨vs, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨v, hv, h3⟩; split at h3
    · rename_i hlt; cases h3
      exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmTuple_eq hA h1, hA _ _ hv]; simp only [hlt, ↓reduceIte])
    · cases h3
  | natOp d op a b =>
    rcases rmBind_eq_some hR with ⟨va, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨vb, h3, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmNat_eq hA h1, rmNat_eq hA h3, runBinOp_eq])
  | mkCons d hd tl =>
    rcases rmBind_eq_some hR with ⟨vh, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨xs, h3, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmList_eq hA h3, hA _ _ h1])
  | bytesEq d a b =>
    rcases rmBind_eq_some hR with ⟨ba, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨bb, h3, hEq⟩; cases hEq
    have hDec : decide (ba = bb) = (ba == bb) := by
      cases h : (ba == bb) with
      | true => exact decide_eq_true (beq_iff_eq.mp h)
      | false => exact decide_eq_false (fun he => by rw [he, beq_self_eq_true] at h; cases h)
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmBytes_eq hA h1, rmBytes_eq hA h3]; dsimp only; rw [hDec])
  | bytesLt d a b | bytesConcat d a b =>
    rcases rmBind_eq_some hR with ⟨ba, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨bb, h3, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmBytes_eq hA h1, rmBytes_eq hA h3])
  | bytesSlice d src off len =>
    rcases rmBind_eq_some hR with ⟨bs, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨o, h3, h4⟩; rcases rmBind_eq_some h4 with ⟨l, h5, h6⟩
    split at h6
    · rename_i hle; cases h6
      exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmBytes_eq hA h1, rmNat_eq hA h3, rmNat_eq hA h5]; simp only [hle, ↓reduceIte])
    · cases h6
  | bytesXor d a b =>
    rcases rmBind_eq_some hR with ⟨ba, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨bb, h3, h4⟩; split at h4
    · rename_i hlen; cases h4
      exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmBytes_eq hA h1, rmBytes_eq hA h3]; simp only [hlen, ↓reduceIte])
    · cases h4
  | bytesAt d src idx =>
    rcases rmBind_eq_some hR with ⟨bs, h1, h2⟩; rcases rmBind_eq_some h2 with ⟨i, h3, h4⟩; rcases rmBind_eq_some h4 with ⟨b, hb, hEq⟩; cases hEq
    exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmBytes_eq hA h1, rmNat_eq hA h3]; dsimp only; rw [hb]; rfl)
  | bytesOfByte d bv =>
    rcases rmBind_eq_some hR with ⟨b, h1, h2⟩; split at h2
    · rename_i hlt; cases h2
      exact runAtom_ret hA d _ _ (by dsimp only [FunVM.Syntax.evalPureAtom]; rw [rmNat_eq hA h1]; simp only [hlt, ↓reduceIte])
    · cases h2
  | _ => cases hR

private theorem runBlock_sound_aux : ∀ (s : FStmt) {m m' : RegMap} {c : FCost} {env : FEnv},
    EnvAgrees env m → runBlock s m = some (m', c) →
    ∃ env', evalPureBlock s env = some (env', c) ∧ EnvAgrees env' m' ∧
      (∀ r, rmGet m' r = none → env' r = env r) ∧ (∀ r, rmGet m' r = none → rmGet m r = none) := by
  intro s; induction s with
  | skip => intro _ _ _ env hA hR; cases hR; exact ⟨env, rfl, hA, fun _ _ => rfl, fun _ h => h⟩
  | seq s1 s2 ih1 ih2 =>
    intro m m' c env hA hR
    rcases rmBind2_eq_some hR with ⟨m1, c1, h1, h2⟩; rcases rmBind2_eq_some h2 with ⟨m2, c2, h3, hEq⟩; cases hEq
    rcases ih1 hA h1 with ⟨e1, hE1, hA1, hP1, hM1⟩
    rcases ih2 hA1 h3 with ⟨e2, hE2, hA2, hP2, hM2⟩
    exact ⟨e2, by dsimp only [evalPureBlock]; rw [hE1]; dsimp only; rw [hE2], hA2,
      fun r hr => (hP2 r hr).trans (hP1 r (hM2 r hr)), fun r hr => hM1 r (hM2 r hr)⟩
  | ifTrue cond sT sE ihT ihE =>
    intro m m' c env hA hR
    rcases rmBind_eq_some hR with ⟨b, hb, h1⟩
    cases b with
    | true =>
      rcases rmBind2_eq_some h1 with ⟨m1, c1, h2, hEq⟩; cases hEq
      rcases ihT hA h2 with ⟨e1, hE1, hA1, hP1, hM1⟩
      exact ⟨e1, by dsimp only [evalPureBlock]; rw [rmBool_eq hA hb]; dsimp only; rw [hE1], hA1, hP1, hM1⟩
    | false =>
      rcases rmBind2_eq_some h1 with ⟨m1, c1, h2, hEq⟩; cases hEq
      rcases ihE hA h2 with ⟨e1, hE1, hA1, hP1, hM1⟩
      exact ⟨e1, by dsimp only [evalPureBlock]; rw [rmBool_eq hA hb]; dsimp only; rw [hE1], hA1, hP1, hM1⟩
  | _ => intro _ _ _ _ hA hR; exact runAtom_sound hA hR

theorem runBlock_sound {s : FStmt} {m m' : RegMap} {c : FCost} {env : FEnv}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m', c)) :
    ∃ env', evalPureBlock s env = some (env', c) ∧ EnvAgrees env' m' ∧
      (∀ r, rmGet m' r = none → env' r = env r) := by
  rcases runBlock_sound_aux s hA hR with ⟨e, h1, h2, h3, _⟩; exact ⟨e, h1, h2, h3⟩

private theorem runPrefix_sound_aux : ∀ (n : Nat) {s sRest : FStmt} {m m' : RegMap} {c0 cPre : FCost} {env : FEnv},
    EnvAgrees env m → runPrefix n s m c0 = some (sRest, m', cPre) →
    ∃ env', evalPurePrefix n s env c0 = some (sRest, env', cPre) ∧ EnvAgrees env' m' ∧
      (∀ r, rmGet m' r = none → env' r = env r) ∧ (∀ r, rmGet m' r = none → rmGet m r = none) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ env hA hR; cases hR; exact ⟨env, rfl, hA, fun _ _ => rfl, fun _ h => h⟩
  | succ n ih =>
    intro s sRest m m' c0 cPre env hA hR
    cases s with
    | seq s1 s2 =>
      rcases rmBind2_eq_some hR with ⟨m1, c1, h1, h2⟩
      rcases runBlock_sound_aux s1 hA h1 with ⟨e1, hE1, hA1, hP1, hM1⟩
      rcases ih hA1 h2 with ⟨e2, hE2, hA2, hP2, hM2⟩
      exact ⟨e2, by dsimp only [evalPurePrefix]; rw [hE1]; exact hE2, hA2,
        fun r hr => (hP2 r hr).trans (hP1 r (hM2 r hr)), fun r hr => hM1 r (hM2 r hr)⟩
    | _ => cases hR

theorem runPrefix_sound {n : Nat} {s sRest : FStmt} {m m' : RegMap} {c0 cPre : FCost} {env : FEnv}
    (hA : EnvAgrees env m) (hR : runPrefix n s m c0 = some (sRest, m', cPre)) :
    ∃ env', evalPurePrefix n s env c0 = some (sRest, env', cPre) ∧ EnvAgrees env' m' ∧
      (∀ r, rmGet m' r = none → env' r = env r) := by
  rcases runPrefix_sound_aux n hA hR with ⟨e, h1, h2, h3, _⟩; exact ⟨e, h1, h2, h3⟩

theorem evalOk_peel_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env : FEnv} {m m' : RegMap} {cPre : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runPrefix n s m {} = some (sRest, m', cPre))
    (hRest : ∀ env', EnvAgrees env' m' → (∀ r, rmGet m' r = none → env' r = env r) →
      EvalOk oracleSem p fuel sRest env' comp (fun a e c => post a e (cPre + c))) :
    EvalOk oracleSem p fuel s env comp post := by
  rcases runPrefix_sound hA hR with ⟨env', hPre, hA', hP'⟩
  exact EvalOk.peel_prefix hPre (hRest env' hA' hP')

theorem evalOk_of_runBlock {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {m m' : RegMap} {c : FCost}
    {α : Type} {a : α} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m', c)) (hComp : comp = pure a)
    (hPost : ∀ env', EnvAgrees env' m' → (∀ r, rmGet m' r = none → env' r = env r) → post a env' c) :
    EvalOk oracleSem p fuel s env comp post := by
  rcases runBlock_sound hA hR with ⟨env', hPB, hA', hP'⟩
  exact (EvalOk.of_evalPureBlock hPB (hPost env' hA' hP')).conseq hComp.symm (fun _ _ _ h => h)

theorem evalOk_peel {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env : FEnv} {m m' : RegMap} {cPre : FCost}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runPrefix n s m {} = some (sRest, m', cPre))
    (hRest : ∀ env', EnvAgrees env' m' →
      EvalOk oracleSem p fuel sRest env' comp (fun a e c => post a e (cPre + c))) :
    EvalOk oracleSem p fuel s env comp post :=
  evalOk_peel_regs hA hR fun env' hA' _ => hRest env' hA'

theorem evalOk_block {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {m m' : RegMap} {c : FCost}
    {α : Type} {a : α} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m', c)) (hComp : comp = pure a)
    (hPost : ∀ env', EnvAgrees env' m' → post a env' c) :
    EvalOk oracleSem p fuel s env comp post :=
  evalOk_of_runBlock hA hR hComp fun env' hA' _ => hPost env' hA'

theorem evalFStmt_of_runBlock {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} (fuel : Nat) {s : FStmt} {env : FEnv} {m m' : RegMap} {c : FCost}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m', c)) :
    ∃ env', evalFStmt oracleSem p fuel s env = pure (some (env', c)) ∧
      EnvAgrees env' m' ∧ (∀ r, rmGet m' r = none → env' r = env r) := by
  rcases runBlock_sound hA hR with ⟨env', hPB, hA', hP'⟩
  exact ⟨env', ShcrEvalBase.evalFStmt_of_evalPureBlock fuel hPB, hA', hP'⟩

private theorem evalFStmt_peel_prefix_aux {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} : ∀ (n : Nat) {s sRest : FStmt} {env env1 env2 : FEnv} {c0 c1 c2 : FCost},
    evalPurePrefix n s env c0 = some (sRest, env1, c1) →
    evalFStmt oracleSem p fuel sRest env1 = pure (some (env2, c2)) →
    ∃ c, evalFStmt oracleSem p fuel s env = pure (some (env2, c)) ∧ c0 + c = c1 + c2 := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ hPre hRest; cases hPre; exact ⟨_, hRest, rfl⟩
  | succ n ih =>
    intro s sRest env env1 env2 c0 c1 c2 hPre hRest
    cases s with
    | seq s1 s2 =>
      dsimp only [evalPurePrefix] at hPre
      cases h1 : evalPureBlock s1 env with
      | none => rw [h1] at hPre; cases hPre
      | some r1 =>
        rw [h1] at hPre
        rcases ih hPre hRest with ⟨c2', hE2, hEq⟩
        refine ⟨r1.2 + c2', ?_, by rw [← FunVM.Syntax.FCost.add_assoc, hEq]⟩
        rw [FunVM.Syntax.evalFStmt_seq, ShcrEvalBase.evalFStmt_of_evalPureBlock fuel h1]
        simp only [FunVM.Syntax.fOptBind, FunVM.Syntax.fOptMap, pure_bind, hE2]
    | _ => cases hPre

theorem evalFStmt_block_regs_ex {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {s : FStmt} {env : FEnv} {m m1 : RegMap} {c1 : FCost}
    {P : FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runBlock s m = some (m1, c1))
    (hPost : ∀ env1, EnvAgrees env1 m1 → (∀ r, rmGet m1 r = none → env1 r = env r) → P env1 c1) :
    ∃ e' c, evalFStmt oracleSem p fuel s env = pure (some (e', c)) ∧ P e' c := by
  rcases evalFStmt_of_runBlock fuel hA hR with ⟨e1, hE1, hA1, hP1⟩
  exact ⟨e1, c1, hE1, hPost e1 hA1 hP1⟩

theorem EnvAgrees.get_bool {env : FEnv} {m : RegMap} (hA : EnvAgrees env m)
    (r : FunVM.Syntax.FVar) {b1 b2 : Bool} (hr : rmGet m r = some (.bool b1)) (hb : b1 = b2) :
    env r = .bool b2 :=
  (hA.get r hr).trans (congrArg FVal.bool hb)

theorem evalFStmt_peel_regs_ex {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel n : Nat} {s sRest : FStmt} {env : FEnv} {m m1 : RegMap} {c1 : FCost}
    {P : FEnv → FCost → Prop}
    (hA : EnvAgrees env m) (hR : runPrefix n s m {} = some (sRest, m1, c1))
    (hRest : ∀ env1, EnvAgrees env1 m1 → (∀ r, rmGet m1 r = none → env1 r = env r) →
      ∃ e2 c2, evalFStmt oracleSem p fuel sRest env1 = pure (some (e2, c2)) ∧ P e2 (c1 + c2)) :
    ∃ e' c, evalFStmt oracleSem p fuel s env = pure (some (e', c)) ∧ P e' c := by
  rcases runPrefix_sound hA hR with ⟨e1, hPre, hA1, hP1⟩
  rcases hRest e1 hA1 hP1 with ⟨e2, c2, hE2, hP2⟩
  rcases evalFStmt_peel_prefix_aux n hPre hE2 with ⟨c, hEc, hEq⟩
  rw [FunVM.Syntax.FCost.add_zero_left] at hEq
  exact ⟨e2, c, hEc, hEq ▸ hP2⟩

theorem evalOk_call_regs {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W}
    {p : FProg} {fuel : Nat} {dst fnId : Nat} {args : List FunVM.Syntax.FVar} {env : FEnv}
    {m : RegMap} {argVals : List FVal} {fn : FFunc}
    {α : Type} {comp : OracleComp (unifSpec + W) α} {post : α → FEnv → FCost → Prop}
    (hfn : p[fnId]? = some fn) (harity : args.length = fn.arity)
    (hA : EnvAgrees env m) (hArgs : rmGetList m args = some argVals)
    (hBody : EvalOk oracleSem p fuel fn.body (mkCalleeEnv argVals) comp
      (fun a e0 c0 => post a (Function.update env dst (e0 0)) ({ steps := args.length + 2 } + c0))) :
    EvalOk oracleSem p (fuel + 1) (.call dst fnId args) env comp post := by
  refine EvalOk.call hfn harity ?_
  rw [rmGetList_sound hA hArgs]; exact hBody

/-! ## 5. Zero-`omega` Reflected Linear Arithmetic (`LinExpr`, `CostLe`, & Helpers) -/

theorem nat_le_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem decide_eq_beq_nat (a b : Nat) : decide (a = b) = (a == b) := by
  cases h : (a == b) with
  | true => exact decide_eq_true (beq_iff_eq.mp h)
  | false => exact decide_eq_false (fun he => by rw [he, beq_self_eq_true] at h; cases h)

theorem decide_eq_beq_bytes (a b : Bytes) : decide (a = b) = (a == b) := by
  cases h : (a == b) with
  | true => exact decide_eq_true (beq_iff_eq.mp h)
  | false => exact decide_eq_false (fun he => by rw [he, beq_self_eq_true] at h; cases h)

theorem le_maxB_of_le_2pow14 {n maxB : Nat} (h1 : n ≤ 2 ^ 14) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans h1 (Nat.le_trans (nat_le_ble rfl) hB)

theorem le_maxB_of_le_32 {n maxB : Nat} (h1 : n ≤ 32) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans h1 (Nat.le_trans (nat_le_ble rfl) hB)

theorem le_maxB_of_le_64 {n maxB : Nat} (h1 : n ≤ 64) (hB : 2 ^ 17 ≤ maxB) : n ≤ maxB :=
  Nat.le_trans h1 (Nat.le_trans (nat_le_ble rfl) hB)

theorem uint32_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  simpa [UInt32.toNat_ofNat] using Nat.mod_eq_of_lt h

inductive LinExpr where
  | const (k : Nat)
  | atom (i : Nat)
  | scale (k : Nat) (e : LinExpr)
  | add (a b : LinExpr)

instance : Add LinExpr := ⟨.add⟩
instance : HMul Nat LinExpr LinExpr := ⟨.scale⟩
instance (n : Nat) : OfNat LinExpr n := ⟨.const n⟩

@[expose] def lv (i : Nat) : LinExpr := .atom i
@[expose] def ls (k i : Nat) : LinExpr := .scale k (.atom i)

@[expose] def natGet : List Nat → Nat → Nat
  | [], _ => 0 | x :: _, 0 => x | _ :: xs, i + 1 => natGet xs i

@[expose] def LinExpr.eval (vs : List Nat) : LinExpr → Nat
  | .const k => k
  | .atom i => natGet vs i
  | .scale k e => k * e.eval vs
  | .add a b => a.eval vs + b.eval vs

@[expose] def natVecUnit : Nat → List Nat | 0 => [1] | i + 1 => 0 :: natVecUnit i

@[expose] def natVecAdd : List Nat → List Nat → List Nat
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: natVecAdd xs ys

@[expose] def natVecDot : List Nat → List Nat → Nat
  | _, [] => 0 | [], _ => 0 | v :: vs, c :: cs => c * v + natVecDot vs cs

@[expose] def natVecLe : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, [] => Nat.ble x 0 && natVecLe xs []
  | x :: xs, y :: ys => Nat.ble x y && natVecLe xs ys

@[expose] def LinExpr.norm : LinExpr → List Nat × Nat
  | .const k => ([], k)
  | .atom i => (natVecUnit i, 0)
  | .scale k e => let p := e.norm; (p.1.map (k * ·), k * p.2)
  | .add a b => let p := a.norm; let q := b.norm; (natVecAdd p.1 q.1, p.2 + q.2)

@[expose] def linLe (e1 e2 : LinExpr) : Bool :=
  let p := e1.norm; let q := e2.norm; Nat.ble p.2 q.2 && natVecLe p.1 q.1

@[expose] def linEq (e1 e2 : LinExpr) : Bool := linLe e1 e2 && linLe e2 e1

private theorem natVecDot_unit : ∀ (vs : List Nat) (i : Nat), natVecDot vs (natVecUnit i) = natGet vs i
  | [], 0 => rfl | [], _ + 1 => rfl
  | v :: _, 0 => by simp [natVecUnit, natVecDot, natGet]
  | _ :: vs, i + 1 => by simp [natVecUnit, natVecDot, natGet, natVecDot_unit vs i]

private theorem natVecDot_map_mul (k : Nat) : ∀ (vs cs : List Nat),
    natVecDot vs (cs.map (k * ·)) = k * natVecDot vs cs
  | [], [] => (Nat.mul_zero k).symm
  | [], _ :: _ => (Nat.mul_zero k).symm
  | _ :: _, [] => (Nat.mul_zero k).symm
  | v :: vs, c :: cs => by
      simp only [List.map_cons, natVecDot, natVecDot_map_mul k vs cs, Nat.mul_add, Nat.mul_assoc]

private theorem natVecDot_add : ∀ (vs c1 c2 : List Nat),
    natVecDot vs (natVecAdd c1 c2) = natVecDot vs c1 + natVecDot vs c2
  | [], c1, c2 => by cases c1 <;> cases c2 <;> rfl
  | _ :: _, [], _ => (Nat.zero_add _).symm
  | _ :: _, _ :: _, [] => (Nat.add_zero _).symm
  | v :: vs, x :: xs, y :: ys => by
      simp only [natVecAdd, natVecDot, natVecDot_add vs xs ys, Nat.add_mul]
      rw [Nat.add_assoc (x * v), Nat.add_left_comm (y * v), ← Nat.add_assoc (x * v)]

private theorem natVecDot_le : ∀ (vs c1 c2 : List Nat), natVecLe c1 c2 = true →
    natVecDot vs c1 ≤ natVecDot vs c2
  | [], [], _, _ => Nat.zero_le _
  | [], _ :: _, _, _ => Nat.zero_le _
  | _ :: _, [], _, _ => Nat.zero_le _
  | v :: vs, x :: xs, [], h => by
      simp only [natVecLe, Bool.and_eq_true] at h
      have hx : x = 0 := Nat.eq_zero_of_le_zero (nat_le_ble h.1)
      have hxs : natVecDot vs xs ≤ natVecDot vs [] := natVecDot_le vs xs [] h.2
      simp only [natVecDot, hx, Nat.zero_mul, Nat.zero_add] at hxs ⊢; exact hxs
  | v :: vs, x :: xs, y :: ys, h => by
      simp only [natVecLe, Bool.and_eq_true] at h
      exact Nat.add_le_add (Nat.mul_le_mul_right v (nat_le_ble h.1)) (natVecDot_le vs xs ys h.2)

private theorem linExpr_eval_norm (vs : List Nat) : ∀ (e : LinExpr),
    e.eval vs = natVecDot vs e.norm.1 + e.norm.2
  | .const k => by simp [LinExpr.eval, LinExpr.norm, natVecDot]
  | .atom i => by simp [LinExpr.eval, LinExpr.norm, natVecDot_unit]
  | .scale k e => by
      simp only [LinExpr.eval, LinExpr.norm, linExpr_eval_norm vs e, Nat.mul_add, natVecDot_map_mul]
  | .add a b => by
      simp only [LinExpr.eval, LinExpr.norm, linExpr_eval_norm vs a, linExpr_eval_norm vs b, natVecDot_add]
      rw [Nat.add_assoc (natVecDot vs a.norm.1), Nat.add_left_comm a.norm.2, ← Nat.add_assoc (natVecDot vs a.norm.1)]

theorem linLe_sound (vs : List Nat) (e1 e2 : LinExpr) (h : linLe e1 e2 = true) :
    e1.eval vs ≤ e2.eval vs := by
  simp only [linLe, Bool.and_eq_true] at h
  rw [linExpr_eval_norm vs e1, linExpr_eval_norm vs e2]
  exact Nat.add_le_add (natVecDot_le vs _ _ h.2) (nat_le_ble h.1)

theorem linEq_sound (vs : List Nat) (e1 e2 : LinExpr) (h : linEq e1 e2 = true) :
    e1.eval vs = e2.eval vs := by
  simp only [linEq, Bool.and_eq_true] at h
  exact Nat.le_antisymm (linLe_sound vs e1 e2 h.1) (linLe_sound vs e2 e1 h.2)

@[expose] def CostLe (c : FCost) (q s b h : Nat) : Prop :=
  c.q ≤ q ∧ c.steps ≤ s ∧ c.bulk ≤ b ∧ c.heap ≤ h

theorem costLe_add_le {c1 c2 : FCost} {q1 s1 b1 h1 q2 s2 b2 h2 q s b h : Nat}
    (hc1 : CostLe c1 q1 s1 b1 h1) (hc2 : CostLe c2 q2 s2 b2 h2)
    (hq : q1 + q2 ≤ q) (hs : s1 + s2 ≤ s) (hb : b1 + b2 ≤ b) (hh : h1 + h2 ≤ h) :
    CostLe (c1 + c2) q s b h :=
  ⟨Nat.le_trans (Nat.add_le_add hc1.1 hc2.1) hq,
   Nat.le_trans (Nat.add_le_add hc1.2.1 hc2.2.1) hs,
   Nat.le_trans (Nat.add_le_add hc1.2.2.1 hc2.2.2.1) hb,
   Nat.le_trans (Nat.add_le_add hc1.2.2.2 hc2.2.2.2) hh⟩

theorem nat_add_const_le {x1 x2 k1 k2 K X : Nat}
    (h1 : x1 ≤ k1) (h2 : x2 ≤ X + k2) (hK : Nat.ble (k1 + k2) K = true) : x1 + x2 ≤ X + K := by
  have h := Nat.add_le_add h1 h2; rw [Nat.add_left_comm k1 X k2] at h
  exact Nat.le_trans h (Nat.add_le_add_left (nat_le_ble hK) X)

theorem nat_const_add_le {x1 x2 k1 k2 K X : Nat}
    (h1 : x1 ≤ X + k1) (h2 : x2 ≤ k2) (hK : Nat.ble (k1 + k2) K = true) : x1 + x2 ≤ X + K := by
  have h := Nat.add_le_add h1 h2; rw [Nat.add_assoc X k1 k2] at h
  exact Nat.le_trans h (Nat.add_le_add_left (nat_le_ble hK) X)

theorem nat_le_const_add {x k1 k2 X : Nat} (h : x ≤ k1) (hK : Nat.ble k1 k2 = true) : x ≤ X + k2 :=
  Nat.le_trans h (Nat.le_trans (nat_le_ble hK) (Nat.le_add_left k2 X))

theorem costLe_add_const {x1 x2 a k1 k2 K X : Nat}
    (h1 : x1 ≤ k1) (h2 : x2 ≤ a * X + k2) (hK : Nat.ble (k1 + k2) K = true) :
    x1 + x2 ≤ a * X + K := by
  have h := Nat.add_le_add h1 h2
  rw [Nat.add_left_comm k1 (a * X) k2] at h
  exact Nat.le_trans h (Nat.add_le_add_left (nat_le_ble hK) (a * X))

theorem costLe_const_add {x1 x2 a k1 k2 K X : Nat}
    (h1 : x1 ≤ a * X + k1) (h2 : x2 ≤ k2) (hK : Nat.ble (k1 + k2) K = true) :
    x1 + x2 ≤ a * X + K := by
  have h := Nat.add_le_add h1 h2
  rw [Nat.add_assoc (a * X) k1 k2] at h
  exact Nat.le_trans h (Nat.add_le_add_left (nat_le_ble hK) (a * X))

theorem costLe_lin2 {x1 x2 a1 k1 a2 k2 A K X : Nat}
    (h1 : x1 ≤ a1 * X + k1) (h2 : x2 ≤ a2 * X + k2)
    (hA : Nat.ble (a1 + a2) A = true) (hK : Nat.ble (k1 + k2) K = true) :
    x1 + x2 ≤ A * X + K := by
  have h := Nat.add_le_add h1 h2
  have hR : (a1 * X + k1) + (a2 * X + k2) = (a1 + a2) * X + (k1 + k2) := by
    rw [Nat.add_mul, Nat.add_assoc (a1 * X), Nat.add_left_comm k1, ← Nat.add_assoc (a1 * X)]
  rw [hR] at h; exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul_right X (nat_le_ble hA)) (nat_le_ble hK))

theorem costLe_lin3 {x1 x2 x3 a1 k1 a2 k2 a3 k3 A K X : Nat}
    (h1 : x1 ≤ a1 * X + k1) (h2 : x2 ≤ a2 * X + k2) (h3 : x3 ≤ a3 * X + k3)
    (hA : Nat.ble (a1 + a2 + a3) A = true) (hK : Nat.ble (k1 + k2 + k3) K = true) :
    x1 + x2 + x3 ≤ A * X + K :=
  costLe_lin2 (costLe_lin2 h1 h2 (Nat.ble_eq.mpr (Nat.le_refl _)) (Nat.ble_eq.mpr (Nat.le_refl _))) h3 hA hK

theorem costLe_lin4 {x1 x2 x3 x4 a1 k1 a2 k2 a3 k3 a4 k4 A K X : Nat}
    (h1 : x1 ≤ a1 * X + k1) (h2 : x2 ≤ a2 * X + k2) (h3 : x3 ≤ a3 * X + k3) (h4 : x4 ≤ a4 * X + k4)
    (hA : Nat.ble (a1 + a2 + a3 + a4) A = true) (hK : Nat.ble (k1 + k2 + k3 + k4) K = true) :
    x1 + x2 + x3 + x4 ≤ A * X + K :=
  costLe_lin2 (costLe_lin3 h1 h2 h3 (Nat.ble_eq.mpr (Nat.le_refl _)) (Nat.ble_eq.mpr (Nat.le_refl _))) h4 hA hK

end

end Computational.Proofs.WordRAMVM.FunVM.Pqxdh.KeyInd.SigEvalBase
