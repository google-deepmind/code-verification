/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Prim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdClear -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhSigBound -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC1 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuthPrf -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC4
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC5
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdPre
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdPreSample
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhD
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhF
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 `G4_fn` Case-A (`DH1`) `GapDhWithSign` reduction (`fgAuth1KeyGapDhRecvAdv`)

Defines the traced `.g4_fn` (`checkAuth = false`) simulation `runAuthM5G4Trace`, the 4-clause
Case-A `DH1` bad event `badAuthM5Dh1Latched` (covering `advKeys` `pow8` collisions, `advRoLog`,
all non-ideal `send` records including `spqrInitSend = none` rejects, and all `recv` records),
and the one-key `GapDhWithSign` reduction `fgAuth1KeyGapDhRecvAdv`, proving:
`Pr[badAuthM5Dh1Latched] ≤ N_spk_tot * N_id * GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh1Key

namespace Proofs.SignalPqxdh.Security

/-! ## Traced `.g4_fn` state and 4-clause `DH1` bad event -/

/-- Traced `.g4_fn` state augmenting `AuthM5State S` with adversary RO log, non-ideal send
records, responder handshake records, and sticky latched `DH1` pairs. -/
structure AuthM5G4TraceState (S : Setup) where
  mst        : AuthM5State S
  advRoLog   : List Bytes := []
  sendRecs   : List (Nat × Bytes) := []
  respRecs   : List AuthRespRecord := []
  latchedDh1 : List (Nat × Nat) := []

@[expose] def AuthM5G4TraceState.empty (S : Setup) (secb : Bool) : AuthM5G4TraceState S :=
  { mst := AuthM5State.empty S secb }

/-- Pure `DH1` candidate computed from a non-ideal send record `(uVal, bundle.spkB)`. -/
@[expose] def initSendRecDh1Cand (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes))
    (rec : Nat × Bytes) : Bytes :=
  let spkSk := lookupAuthSpkSkTake S P spkBundles advKeyPows rec.2
  let ikAPk := lookupSenderIkPk principals rec.1
  P.x25519 spkSk ikAPk

/-- 4-clause per-index Case-A (`DH1`) bad event at `(uIdx, bIdx)`:
1. KOSK-registered adversarial key collides modulo `pow8` with `uEntry.ikAPk`;
2. an adversary `roQuery` entry matches `DH1 = x25519 uEntry.secIKA0 bEntry.spkPk`;
3. a non-ideal `send` record produces `DH1`;
4. a `recv` record produces `DH1`. -/
@[expose] def badAuthM5Dh1At {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord) : Bool :=
  match st.principals.find? (fun (u, _) => u == uIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some (_, uEntry), some (_, bEntry) =>
    let zTarget := P.x25519 uEntry.secIKA0 bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    let advKeyPows := st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
    !uEntry.corrupted &&
    ((advKeyPows.take maxLen).any (fun (_, powPk) => powPk == P.pow8 uEntry.ikAPk) ||
     (advRoLog.take maxLen).any (fun sec => extractDh1 sec == zTarget) ||
     (sendRecs.take S.N_dh).any (fun rec =>
       initSendRecDh1Cand S P st.principals spkErased advKeyPows rec == zTarget) ||
     (respRecs.take S.N_sess_tot).any (fun r =>
       respAuthDh1Cand S P spkErased r == zTarget))
  | _, _ => false

@[expose] def latchDh1M5ForPrincipal (S : Setup) (P : Primitives) (uVal : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (latched : List (Nat × Nat)) : List (Nat × Nat) :=
  let maxLen := max st.advKeys.length advRoLog.length
  ((List.range S.N_spk_tot).filter (fun bIdx =>
    badAuthM5Dh1At P maxLen uVal bIdx st advRoLog sendRecs respRecs)).map
      (fun bIdx => (uVal, bIdx)) ++ latched

/-- Sticky per-index `DH1` bad event on `AuthM5G4TraceState S`. -/
@[expose] def badAuthM5Dh1LatchedAt {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  tr.latchedDh1.contains (uIdx, bIdx) ||
    badAuthM5Dh1At P maxLen uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs

/-- Disjunction of `badAuthM5Dh1LatchedAt` over all `(uIdx, bIdx) ∈ range N_id × range N_spk_tot`. -/
@[expose] def badAuthM5Dh1Latched {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  (List.range S.N_id).any (fun uIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthM5Dh1LatchedAt P maxLen uIdx bIdx tr))

theorem badAuthM5Dh1At_imp_max {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (h : badAuthM5Dh1At P maxLen uIdx bIdx st advRoLog sendRecs respRecs = true) :
    badAuthM5Dh1At P (max st.advKeys.length advRoLog.length) uIdx bIdx st advRoLog sendRecs
      respRecs = true := by
  unfold badAuthM5Dh1At at h ⊢
  revert h
  cases st.principals.find? (fun (u, _) => u == uIdx) with
  | none => intro h; cases h
  | some up =>
    rcases up with ⟨_, uEntry⟩
    cases st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => intro h; cases h
    | some bp =>
      rcases bp with ⟨_, bEntry⟩
      dsimp only
      have hTake1 : (st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).take
          (max st.advKeys.length advRoLog.length) =
          st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)) :=
        List.take_of_length_le (by rw [List.length_map]; exact Nat.le_max_left _ _)
      have hTake2 : advRoLog.take (max st.advKeys.length advRoLog.length) = advRoLog :=
        List.take_of_length_le (Nat.le_max_right _ _)
      rw [hTake1, hTake2]
      intro h
      rcases Bool.and_eq_true_iff.mp h with ⟨hNC, hOr⟩
      refine Bool.and_eq_true_iff.mpr ⟨hNC, ?_⟩
      rcases Bool.or_eq_true_iff.mp hOr with hOr123 | hOr4
      · rcases Bool.or_eq_true_iff.mp hOr123 with hOr12 | hOr3
        · rcases Bool.or_eq_true_iff.mp hOr12 with hOr1 | hOr2
          · rcases List.any_eq_true.mp hOr1 with ⟨p, hp, hEq⟩
            exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
              (Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr
                ⟨p, List.mem_of_mem_take hp, hEq⟩))))))
          · rcases List.any_eq_true.mp hOr2 with ⟨sec, hSec, hEq⟩
            exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl
              (Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                ⟨sec, List.mem_of_mem_take hSec, hEq⟩))))))
        · exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr hOr3)))
      · exact Bool.or_eq_true_iff.mpr (Or.inr hOr4)

theorem mem_latchDh1M5ForPrincipal_iff {S : Setup} (P : Primitives) (uVal : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (latched : List (Nat × Nat)) (uIdx bIdx : ℕ) :
    (uIdx, bIdx) ∈ latchDh1M5ForPrincipal S P uVal st advRoLog sendRecs respRecs latched ↔
      (uIdx = uVal ∧ bIdx < S.N_spk_tot ∧
        badAuthM5Dh1At P (max st.advKeys.length advRoLog.length) uVal bIdx st advRoLog sendRecs
          respRecs = true) ∨
      (uIdx, bIdx) ∈ latched := by
  unfold latchDh1M5ForPrincipal
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨b', hb', hEq⟩ | hMem)
    · injection hEq with hu hb; subst hu; subst hb
      rcases List.mem_filter.mp hb' with ⟨hR, hB⟩
      exact Or.inl ⟨rfl, List.mem_range.mp hR, hB⟩
    · exact Or.inr hMem
  · rintro (⟨rfl, hbLt, hB⟩ | hMem)
    · exact Or.inl ⟨bIdx, List.mem_filter.mpr ⟨List.mem_range.mpr hbLt, hB⟩, rfl⟩
    · exact Or.inr hMem

theorem prob_badAuthM5Dh1Latched_le_sum {S : Setup} (P : Primitives) (maxLen : ℕ)
    {α : Type} (mx : ProbComp α) (proj : α → AuthM5G4TraceState S) :
    (𝒟[mx >>= fun x => pure (badAuthM5Dh1Latched P maxLen (proj x))] {true}).toReal ≤
      ∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[mx >>= fun x =>
          pure (badAuthM5Dh1LatchedAt P maxLen uIdx bIdx (proj x))] {true}).toReal := by
  unfold badAuthM5Dh1Latched
  exact toReal_any_double_range_le_sum2 mx S.N_id S.N_spk_tot
    (fun uIdx bIdx x => badAuthM5Dh1LatchedAt P maxLen uIdx bIdx (proj x))

/-! ## Traced `.g4_fn` (`checkAuth = false`) step and pre-sampled variant -/

/-- Traced `.g4_fn` `send` step (records `(u.val, bundle.spkB)` in `sendRecs` for every non-ideal
send that reaches `evalHkdfOrRo`, even if `spqrInitSend` later returns `none`). -/
@[expose] def authM5G4TraceSendStep (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (tr : AuthM5G4TraceState S) : ProbComp (AuthResponse × AuthM5G4TraceState S) := do
  let mst := tr.mst
  let hst := mst.hyb
  let st := hst.base
  if m0.length != m1.length then return (.noneResp, tr)
  if st.usedSendSessions.contains sid then return (.noneResp, tr)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, tr)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then
    return (.noneResp, tr)
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, tr)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, tr)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, tr)
  let ekAPk := P.x25519Base ekASk
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let sendRecs' := if isIdealSend then tr.sendRecs else (u.val, bundle.spkB) :: tr.sendRecs
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKey, roCache') ←
    if isIdealSend then do
      let dk ← sampleDRKey96
      pure (dk, st.roCache)
    else
      evalHkdfOrRo true P st.roCache secrets
  let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  let ((rk1, ck1_0), rootRoCache') ←
    if isIdealSend then do
      let r ← sampleBytes32
      let c ← sampleBytes32
      pure ((r, c), st.rootRoCache)
    else
      evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } } }
  let (mkSeed, ck1_1) ←
    if isIdealSend then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else
      pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
    | return (.noneResp, { tr with mst := mstPersisted, sendRecs := sendRecs' })
  let deriveMessageKeys ←
    if isIdealSend then
      sampleMessageKeys80
    else
      pure (P.deriveMsgKeys mkSeed spqrSalt?)
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  let (resp, mst') := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst
  return (resp, { tr with mst := mst', sendRecs := sendRecs' })

/-- Live traced `.g4_fn` (`checkAuth = false`) step. -/
@[expose] def authM5G4TraceStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (tr : AuthM5G4TraceState S) : ProbComp (AuthResponse × AuthM5G4TraceState S) := do
  match q with
  | .corruptIK u =>
    let latched' :=
      latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs
        tr.latchedDh1
    let (resp, mst') ← authM5Step .g4_fn false S P (.corruptIK u) tr.mst
    return (resp, { tr with mst := mst', latchedDh1 := latched' })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, tr)
    authM5G4TraceSendStep S P (.sendOPK u i) u bundle m0 m1 tr
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, tr)
    authM5G4TraceSendStep S P (.sendNoOPK u i) u bundle m0 m1 tr
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: tr.respRecs
      else tr.respRecs
    let (resp, mst') ← authM5Step .g4_fn false S P (.recvOPK k j o msg) tr.mst
    return (resp, { tr with mst := mst', respRecs := respRecs' })
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: tr.respRecs
      else tr.respRecs
    let (resp, mst') ← authM5Step .g4_fn false S P (.recvNoOPK k j l msg) tr.mst
    return (resp, { tr with mst := mst', respRecs := respRecs' })
  | .roQuery secrets =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roQuery secrets) tr.mst
    return (resp, { tr with mst := mst', advRoLog := secrets :: tr.advRoLog })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other tr.mst
    return (resp, { tr with mst := mst' })

/-- Target-pre-sampled traced `.g4_fn` (`checkAuth = false`) step. -/
private def authM5G4TracePreStep (uIdx bIdx : ℕ) (optUsk optVsk : Option Bytes)
    (S : Setup) (P : Primitives) (q : AuthQuery S) (tr : AuthM5G4TraceState S) :
    ProbComp (AuthResponse × AuthM5G4TraceState S) := do
  match q with
  | .initPrin u =>
    let (resp, st') ← (fgPreAuthInitPrin1Key true uIdx optUsk S P u).run tr.mst.hyb.base
    return (resp, { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base := st' } } })
  | .genSPK u j =>
    let (resp, st') ← (fgPreAuthGenSPK bIdx optVsk S P u j).run tr.mst.hyb.base
    return (resp, { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base := st' } } })
  | q_other => authM5G4TraceStep S P q_other tr

private def pqxdhAuthM5G4TracePreImpl (uIdx bIdx : ℕ) (optUsk optVsk : Option Bytes)
    (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5G4TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5G4TracePreStep uIdx bIdx optUsk optVsk S P q)

@[expose] def pqxdhAuthM5G4TraceImpl (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5G4TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5G4TraceStep S P q)

/-- Runs adversary `A` against the traced `.g4_fn` (`checkAuth = false`) oracle. -/
@[expose] def runAuthM5G4Trace (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5G4TraceState S) := do
  let secb ← $ᵗ Bool
  let initSt := AuthM5G4TraceState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5G4TraceState S) ProbComp) +
    pqxdhAuthM5G4TraceImpl S P
  let (b', finalTr) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalTr)

private theorem authM5G4TracePreStep_none_none (uIdx bIdx : ℕ) (S : Setup) (P : Primitives)
    (q : AuthQuery S) (tr : AuthM5G4TraceState S) :
    authM5G4TracePreStep uIdx bIdx none none S P q tr = authM5G4TraceStep S P q tr := by
  cases q with
  | initPrin u =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, fgPreAuthInitPrin1Key_none_eq]
    have hEq : pqxdhAuthImpl1Key S P (.initPrin u) = pqxdhAuthImpl1KeyG true false S P (.initPrin u) := rfl
    rw [hEq, bind_assoc]; refine bind_congr fun _ => by simp
  | genSPK u j =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hEq : fgPreAuthGenSPK bIdx none S P u j = pqxdhAuthImpl1KeyG true false S P (.genSPK u j) := by
      unfold fgPreAuthGenSPK pqxdhAuthImpl1KeyG; rfl
    rw [hEq, bind_assoc]; refine bind_congr fun _ => by simp
  | _ => rfl

theorem map_mst_authM5G4TraceSendStep (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (tr : AuthM5G4TraceState S) :
    Prod.map id AuthM5G4TraceState.mst <$>
      authM5G4TraceSendStep S P sid u bundle m0 m1 tr =
    authM5SendStep .g4_fn S P sid u bundle m0 m1 tr.mst := by
  unfold authM5G4TraceSendStep authM5SendStep
  dsimp only [AuthM5Stage.idealFreshAead, AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend,
    AuthM5Stage.idealMkSend]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, map_pure, Prod.map, id_eq]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : tr.mst.hyb.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, map_pure, Prod.map, id_eq]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  cases tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [map_pure, Prod.map, id_eq]
  | some pu =>
    rcases pu with ⟨_, uEntry⟩; dsimp only
    let isFP : Bool := match findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB with
      | some (_, pEntry) => !pEntry.corrupted | none => false
    change (Prod.map id AuthM5G4TraceState.mst <$>
        (if (!isFP && (m0 != m1)) = true then pure (AuthResponse.noneResp, tr) else _)) =
      (if (!isFP && (m0 != m1)) = true then pure (AuthResponse.noneResp, tr.mst) else _)
    by_cases h3 : (!isFP && (m0 != m1)) = true
    · simp only [h3, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    by_cases h4 : (!koskBundleOk P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
        tr.mst.hyb.base.opkEntries tr.mst.hyb.base.advKeys bundle) = true
    · simp only [h4, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    rw [map_bind]; refine bind_congr fun ekASk => ?_
    rw [map_bind]; refine bind_congr fun kemCoins => ?_
    rw [map_bind]; refine bind_congr fun ephASk => ?_
    rw [map_bind]; refine bind_congr fun spqrCoins => ?_
    by_cases h5 : (!(P.sigVerify (resolveSigPk P tr.mst.hyb.base.principals bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig &&
      P.sigVerify (resolveSigPk P tr.mst.hyb.base.principals bundle.ikB)
        (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
    · simp only [h5, ↓reduceIte, map_pure, Prod.map, id_eq]
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => simp only [map_pure, Prod.map, id_eq]
    | some sc =>
      rcases sc with ⟨ss, kemCt⟩; dsimp only
      rcases hProv : checkBundleProvenanceExact P tr.mst.hyb.base.principals
          tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries bundle with ⟨spkHon, opkHon, pqspkHon⟩
      dsimp only
      cases hPeer : findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB with
      | none =>
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, map_bind, pure_bind]
        refine bind_congr fun dk => ?_
        refine bind_congr fun rkc => ?_
        cases P.spqrInitSend dk.1.pqrKey spqrCoins with
        | none => simp only [map_pure, Prod.map, id_eq]
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; simp only [map_pure, Prod.map, id_eq]
      | some pp =>
        rcases pp with ⟨_, pEntry⟩; dsimp only
        simp only [Option.isSome_some, Bool.true_and]
        by_cases hId : (!pEntry.corrupted ||
            checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle &&
            pqspkHon) = true
        · simp only [hId, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dk => ?_
          refine bind_congr fun rk1 => ?_
          refine bind_congr fun ck1_0 => ?_
          refine bind_congr fun mkSeed => ?_
          refine bind_congr fun ck1_1 => ?_
          cases P.spqrInitSend dk.pqrKey spqrCoins with
          | none => simp only [map_pure, Prod.map, id_eq]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
            rw [map_bind]; refine bind_congr fun mk => ?_
            simp only [map_pure, Prod.map, id_eq]
        · simp only [Bool.eq_false_iff.mpr hId, Bool.false_eq_true, ↓reduceIte, map_bind,
            pure_bind]
          refine bind_congr fun dk => ?_
          refine bind_congr fun rkc => ?_
          cases P.spqrInitSend dk.1.pqrKey spqrCoins with
          | none => simp only [map_pure, Prod.map, id_eq]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; simp only [map_pure, Prod.map, id_eq]

theorem map_mst_authM5G4TraceStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (tr : AuthM5G4TraceState S) :
    Prod.map id AuthM5G4TraceState.mst <$> authM5G4TraceStep S P q tr =
      authM5Step .g4_fn false S P q tr.mst := by
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases h : bundle.opkB?.isNone = true
    · simp only [h, ↓reduceIte, map_pure, Prod.map, id_eq]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact map_mst_authM5G4TraceSendStep S P (.sendOPK u i) u bundle m0 m1 tr
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases h : bundle.opkB?.isSome = true
    · simp only [h, ↓reduceIte, map_pure, Prod.map, id_eq]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact map_mst_authM5G4TraceSendStep S P (.sendNoOPK u i) u bundle m0 m1 tr
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
    unfold authM5G4TraceStep; dsimp only
    rw [map_bind]; conv_rhs => rw [← bind_pure (authM5Step .g4_fn false S P _ tr.mst)]
    refine bind_congr fun p => by simp only [map_pure, Prod.map, id_eq]

/-! ## Pre-sampling equivalence for `runAuthM5G4Trace` -/

private def hasFiredM5Spk (S : Setup) (bIdx : ℕ) (tr : AuthM5G4TraceState S) : Prop :=
  ∃ (u : Fin S.N_id) (j : Fin S.N_recv),
    spkBundleFlatIdx S u j = bIdx ∧
    tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true

private def hasFiredM5Prin (S : Setup) (uIdx : ℕ) (tr : AuthM5G4TraceState S) : Prop :=
  tr.mst.hyb.base.principals.any (fun (idx, _) => idx == uIdx) = true

private theorem spkBundles_any_of_hasFiredM5Spk (S : Setup) (bIdx : ℕ)
    (tr : AuthM5G4TraceState S) (hF : hasFiredM5Spk S bIdx tr)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hSlot : (spkBundleFlatIdx S u j == bIdx) = true) :
    tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true := by
  rcases hF with ⟨u0, j0, hEq0, hAny0⟩
  have hFlat : u.val * S.N_recv + j.val = u0.val * S.N_recv + j0.val := by
    have h := (beq_iff_eq.mp hSlot).trans hEq0.symm
    simpa [spkBundleFlatIdx] using h
  have huEq : u.val = u0.val := by nlinarith [j.isLt, j0.isLt]
  have hjEq : j.val = j0.val := by nlinarith
  rw [huEq, hjEq]; exact hAny0

private theorem authM5SendStep_preserves_prin_spk {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (tr : AuthM5G4TraceState S) (x : AuthResponse × AuthM5G4TraceState S)
    (hx : x ∈ support (authM5G4TraceSendStep S P sid u bundle m0 m1 tr)) :
    x.2.mst.hyb.base.principals = tr.mst.hyb.base.principals ∧
    x.2.mst.hyb.base.spkBundles = tr.mst.hyb.base.spkBundles := by
  have hMap : (x.1, x.2.mst) ∈ support (authM5SendStep .g4_fn S P sid u bundle m0 m1 tr.mst) := by
    rw [← map_mst_authM5G4TraceSendStep S P sid u bundle m0 m1 tr, map_eq_bind_pure_comp,
      MonadAttach.mem_support_bind]
    exact ⟨x, hx, by simp [Prod.map]⟩
  unfold authM5SendStep at hMap
  have hIf : ∀ {α : Type} (c : Bool) (m1 m2 : ProbComp α) (y : α),
      y ∈ support (if c then m1 else m2) → (c = true ∧ y ∈ support m1) ∨ (c = false ∧ y ∈ support m2) := by
    intro _ c _ _ _ hy; cases c with | true => exact Or.inl ⟨rfl, hy⟩ | false => exact Or.inr ⟨rfl, hy⟩
  rcases hIf _ _ _ _ hMap with ⟨_, hP⟩ | ⟨_, hMap⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hP
    injection hP with _ hM; rw [hM]; exact ⟨rfl, rfl⟩
  rcases hIf _ _ _ _ hMap with ⟨_, hP⟩ | ⟨_, hMap⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hP
    injection hP with _ hM; rw [hM]; exact ⟨rfl, rfl⟩
  cases hU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none =>
    rw [hU] at hMap; simp only [support_pure, Set.mem_singleton_iff] at hMap
    injection hMap with _ hM; rw [hM]; exact ⟨rfl, rfl⟩
  | some pu =>
    rw [hU] at hMap; dsimp only at hMap
    rcases hIf _ _ _ _ hMap with ⟨_, hP⟩ | ⟨_, hMap⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hP
      injection hP with _ hM; rw [hM]; exact ⟨rfl, rfl⟩
    rcases hIf _ _ _ _ hMap with ⟨_, hP⟩ | ⟨_, hMap⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hP
      injection hP with _ hM; rw [hM]; exact ⟨rfl, rfl⟩
    simp only [MonadAttach.mem_support_bind] at hMap
    rcases hMap with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hMap⟩
    rcases hIf _ _ _ _ hMap with ⟨_, hP⟩ | ⟨_, hMap⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hP
      injection hP with _ hM; rw [hM]; exact ⟨rfl, rfl⟩
    cases hK : P.kemEncaps bundle.pqspkB kemCoins with
    | none =>
      rw [hK] at hMap; simp only [support_pure, Set.mem_singleton_iff] at hMap
      injection hMap with _ hM; rw [hM]; exact ⟨rfl, rfl⟩
    | some sc =>
      rw [hK] at hMap; dsimp only at hMap
      rcases hProv : checkBundleProvenanceExact P tr.mst.hyb.base.principals
          tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries bundle with ⟨spkHon, opkHon, pqspkHon⟩
      rw [hProv] at hMap; dsimp only at hMap
      simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
        Bool.and_true] at hMap
      cases hPeer : findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB with
      | none =>
        rw [hPeer] at hMap; dsimp only at hMap
        simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true,
          ↓reduceIte, pure_bind] at hMap
        simp only [MonadAttach.mem_support_bind] at hMap
        rcases hMap with ⟨dk, _, _, _, hMap⟩
        cases hSp : P.spqrInitSend dk.1.pqrKey spqrCoins with
        | none =>
          rw [hSp] at hMap; simp only [support_pure, Set.mem_singleton_iff] at hMap
          injection hMap with _ hMst; rw [hMst]; exact ⟨rfl, rfl⟩
        | some sp =>
          rw [hSp] at hMap; dsimp only at hMap
          simp only [support_pure, Set.mem_singleton_iff] at hMap
          unfold finishAuthM5Send at hMap; dsimp only at hMap
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hMap
          injection hMap with _ hMst; rw [hMst]; exact ⟨rfl, rfl⟩
      | some pp =>
        rw [hPeer] at hMap; rcases pp with ⟨_, pEntry⟩; dsimp only at hMap
        simp only [Option.isSome_some, Bool.true_and] at hMap
        by_cases hId : (!pEntry.corrupted ||
            checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle &&
            pqspkHon) = true
        · simp only [hId, ↓reduceIte, pure_bind] at hMap
          simp only [MonadAttach.mem_support_bind] at hMap
          rcases hMap with ⟨dk, _, _, _, _, _, _, _, _, _, hMap⟩
          cases hSp : P.spqrInitSend dk.pqrKey spqrCoins with
          | none =>
            rw [hSp] at hMap; simp only [support_pure, Set.mem_singleton_iff] at hMap
            injection hMap with _ hMst; rw [hMst]; exact ⟨rfl, rfl⟩
          | some sp =>
            rw [hSp] at hMap; dsimp only at hMap
            simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hMap
            rcases hMap with ⟨_, _, hEq⟩
            unfold finishAuthM5Send at hEq; dsimp only at hEq
            simp only [Option.isSome_some, ↓reduceIte] at hEq
            injection hEq with _ hMst; rw [hMst]; exact ⟨rfl, rfl⟩
        · simp only [Bool.eq_false_iff.mpr hId, Bool.false_eq_true, ↓reduceIte,
            pure_bind] at hMap
          simp only [MonadAttach.mem_support_bind] at hMap
          rcases hMap with ⟨dk, _, _, _, hMap⟩
          cases hSp : P.spqrInitSend dk.1.pqrKey spqrCoins with
          | none =>
            rw [hSp] at hMap; simp only [support_pure, Set.mem_singleton_iff] at hMap
            injection hMap with _ hMst; rw [hMst]; exact ⟨rfl, rfl⟩
          | some sp =>
            rw [hSp] at hMap; dsimp only at hMap
            simp only [support_pure, Set.mem_singleton_iff] at hMap
            unfold finishAuthM5Send at hMap; dsimp only at hMap
            simp only [Option.isSome_some, ↓reduceIte] at hMap
            injection hMap with _ hMst; rw [hMst]; exact ⟨rfl, rfl⟩

private theorem authM5Step_recv_preserves_prin_spk {S : Setup} (P : Primitives)
    (q : AuthQuery S) (hq : q matches .recvOPK .. ∨ q matches .recvNoOPK ..)
    (mst : AuthM5State S) (x : AuthResponse × AuthM5State S)
    (hx : x ∈ support (authM5Step .g4_fn false S P q mst)) :
    x.2.hyb.base.principals = mst.hyb.base.principals ∧
    x.2.hyb.base.spkBundles = mst.hyb.base.spkBundles := by
  have hFinOPK : ∀ (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
      (kE : PrincipalEntry) (bE : SpkBundleEntry) (oE : OpkEntry)
      (ut : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
      (hD : AuthHybridState S) (sr : AuthM5RecvScheduleRes S),
      (finishAuthM5RecvOPK false P k j o kE bE oE ut msg hD sr).2.hyb.base.principals = hD.base.principals ∧
      (finishAuthM5RecvOPK false P k j o kE bE oE ut msg hD sr).2.hyb.base.spkBundles = hD.base.spkBundles := by
    intro k j o kE bE oE ut msg hD sr
    unfold finishAuthM5RecvOPK; rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl⟩
    | some _ =>
      cases findHonestPrincipal P hD.base.principals msg.hdr.ikAPk with
      | none => exact ⟨rfl, rfl⟩
      | some sp => dsimp only; split <;> exact ⟨rfl, rfl⟩
  have hFinNoOPK : ∀ (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
      (kE : PrincipalEntry) (bE : SpkBundleEntry)
      (ut : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
      (hD : AuthHybridState S) (sr : AuthM5RecvScheduleRes S),
      (finishAuthM5RecvNoOPK false P k j l kE bE ut msg hD sr).2.hyb.base.principals = hD.base.principals ∧
      (finishAuthM5RecvNoOPK false P k j l kE bE ut msg hD sr).2.hyb.base.spkBundles = hD.base.spkBundles := by
    intro k j l kE bE ut msg hD sr
    unfold finishAuthM5RecvNoOPK; rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl⟩
    | some _ =>
      cases findHonestPrincipal P hD.base.principals msg.hdr.ikAPk with
      | none => exact ⟨rfl, rfl⟩
      | some sp => dsimp only; split <;> exact ⟨rfl, rfl⟩
  cases q with
  | recvOPK k j o msg =>
    unfold authM5Step at hx; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx
    split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
    split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
    split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
    cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; simp at hx; subst hx; exact ⟨rfl, rfl⟩
    | some pk =>
      rw [h1] at hx
      cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; simp at hx; subst hx; exact ⟨rfl, rfl⟩
      | some pb =>
        rw [h2] at hx
        cases h3 : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rw [h3] at hx; simp at hx; subst hx; exact ⟨rfl, rfl⟩
        | some po =>
          rw [h3] at hx; dsimp only at hx
          split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
          split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
          cases h4 : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
          | none => rw [h4] at hx; simp at hx; subst hx; exact ⟨rfl, rfl⟩
          | some ss =>
            rw [h4] at hx
            simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
            rcases hx with ⟨sr, _, rfl⟩
            exact hFinOPK k j o pk.2 pb.2 po.2 _ msg _ sr
  | recvNoOPK k j l msg =>
    unfold authM5Step at hx; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx
    split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
    split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
    split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
    cases h1 : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => rw [h1] at hx; simp at hx; subst hx; exact ⟨rfl, rfl⟩
    | some pk =>
      rw [h1] at hx
      cases h2 : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => rw [h2] at hx; simp at hx; subst hx; exact ⟨rfl, rfl⟩
      | some pb =>
        rw [h2] at hx; dsimp only at hx
        split at hx; · simp at hx; subst hx; exact ⟨rfl, rfl⟩
        cases h4 : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none => rw [h4] at hx; simp at hx; subst hx; exact ⟨rfl, rfl⟩
        | some ss =>
          rw [h4] at hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨sr, _, rfl⟩
          exact hFinNoOPK k j l pk.2 pb.2 _ msg _ sr
  | _ => rcases hq with h | h <;> cases h

private theorem authM5G4TracePreStep_preserves_hasFired {S : Setup}
    (uIdx bIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : AuthQuery S) (tr : AuthM5G4TraceState S) (x : AuthResponse × AuthM5G4TraceState S)
    (hx : x ∈ support (authM5G4TracePreStep uIdx bIdx optUsk optVsk S P q tr)) :
    (∀ b0, hasFiredM5Spk S b0 tr → hasFiredM5Spk S b0 x.2) ∧
    (∀ u0, hasFiredM5Prin S u0 tr → hasFiredM5Prin S u0 x.2) := by
  have hOfEq : x.2.mst.hyb.base.principals = tr.mst.hyb.base.principals →
      x.2.mst.hyb.base.spkBundles = tr.mst.hyb.base.spkBundles →
      (∀ b0, hasFiredM5Spk S b0 tr → hasFiredM5Spk S b0 x.2) ∧
      (∀ u0, hasFiredM5Prin S u0 tr → hasFiredM5Prin S u0 x.2) := by
    intro hP hS
    exact ⟨fun b0 ⟨u, j, h1, h2⟩ => ⟨u, j, h1, hS ▸ h2⟩,
      fun u0 h => by unfold hasFiredM5Prin at h ⊢; rw [hP]; exact h⟩
  cases q with
  | initPrin u =>
    unfold authM5G4TracePreStep fgPreAuthInitPrin1Key at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    split at hx
    · simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, rfl, rfl⟩; exact hOfEq rfl rfl
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, rfl⟩
      exact ⟨fun b0 ⟨u', j', h1, h2⟩ => ⟨u', j', h1, h2⟩,
        fun u0 h => by unfold hasFiredM5Prin at h ⊢; simp [List.any_cons, h]⟩
  | genSPK u j =>
    unfold authM5G4TracePreStep fgPreAuthGenSPK at hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
    split at hx
    · simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, rfl, rfl⟩; exact hOfEq rfl rfl
    · cases hF : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        rw [hF] at hx
        simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, rfl, rfl⟩; exact hOfEq rfl rfl
      | some pu =>
        rw [hF] at hx
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, _, _, _, _, _, _, rfl⟩
        exact ⟨fun b0 ⟨u', j', h1, h2⟩ => ⟨u', j', h1, by simp [List.any_cons, h2]⟩,
          fun u0 h => h⟩
  | corruptIK u =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind] at hx
    cases hF : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      rw [hF] at hx
      simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hOfEq rfl rfl
    | some pu =>
      rw [hF] at hx
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
      refine ⟨fun b0 ⟨u', j', h1, h2⟩ => ⟨u', j', h1, h2⟩, fun u0 h => ?_⟩
      unfold hasFiredM5Prin at h ⊢
      rcases List.any_eq_true.mp h with ⟨⟨idx, e⟩, hMem, hEq⟩
      refine List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨(idx, e), hMem, rfl⟩, ?_⟩
      dsimp only; split_ifs <;> exact hEq
  | sendOPK u i bundle m0 m1 =>
    unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
    by_cases hO : bundle.opkB?.isNone = true
    · simp only [hO, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hOfEq rfl rfl
    · simp only [hO, Bool.false_eq_true, ↓reduceIte] at hx
      rcases authM5SendStep_preserves_prin_spk P (.sendOPK u i) u bundle m0 m1 tr x hx with ⟨hP, hS⟩
      exact hOfEq hP hS
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
    by_cases hO : bundle.opkB?.isSome = true
    · simp only [hO, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hOfEq rfl rfl
    · simp only [hO, Bool.false_eq_true, ↓reduceIte] at hx
      rcases authM5SendStep_preserves_prin_spk P (.sendNoOPK u i) u bundle m0 m1 tr x hx with ⟨hP, hS⟩
      exact hOfEq hP hS
  | recvOPK k j o msg =>
    unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases authM5Step_recv_preserves_prin_spk P (.recvOPK k j o msg) (Or.inl rfl) tr.mst y hy
      with ⟨hP, hS⟩
    exact hOfEq hP hS
  | recvNoOPK k j l msg =>
    unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rcases authM5Step_recv_preserves_prin_spk P (.recvNoOPK k j l msg) (Or.inr rfl) tr.mst y hy
      with ⟨hP, hS⟩
    exact hOfEq hP hS
  | genOPK u j o =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind] at hx
    split at hx
    · simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hOfEq rfl rfl
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩; exact hOfEq rfl rfl
  | roQuery secrets =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩; exact hOfEq rfl rfl
  | roRootQuery rk dh =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩; exact hOfEq rfl rfl
  | revealDhSecrets =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; exact hOfEq rfl rfl
  | registerKey sk =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind] at hx
    cases hR : registerAdvKey P tr.mst.hyb.base.advKeys sk with
    | none =>
      rw [hR] at hx
      simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hOfEq rfl rfl
    | some _ =>
      rw [hR] at hx
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hOfEq rfl rfl

private theorem evalDist_runAuthM5G4Trace_eq_preSample {S : Setup}
    (uIdx bIdx : ℕ) (P : Primitives) (A : AuthAdversary S)
    (obs : Bool × Bool × AuthM5G4TraceState S → ProbComp Bool) :
    𝒟[do
      let uSk ← sampleScalar32
      let vSk ← sampleScalar32
      let secb ← $ᵗ Bool
      let initSt := AuthM5G4TraceState.empty S secb
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5G4TraceState S) ProbComp) +
        pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P
      let (b', finalTr) ← (simulateQ impl A.run).run initSt
      obs (secb, b', finalTr)] =
    𝒟[runAuthM5G4Trace S P A >>= obs] := by
  have hPreV : ∀ (optUsk : Option Bytes) (secb : Bool),
      𝒟[sampleScalar32 >>= fun vSk =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk (some vSk) S P) A.run).run
            (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk none S P) A.run).run
            (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] := by
    intro optUsk secb
    refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 (hasFiredM5Spk S bIdx)
      (pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk none S P)
      (fun vSk => pqxdhAuthM5G4TracePreImpl uIdx bIdx optUsk (some vSk) S P)
      (fun q s hF => ⟨?_, fun x hx =>
        (authM5G4TracePreStep_preserves_hasFired uIdx bIdx optUsk none P q s x hx).1 bIdx hF⟩)
      (fun q s _ => ?_) A.run (AuthM5G4TraceState.empty S secb) (fun x => obs (secb, x.1, x.2))
    · intro vSk
      cases q with
      | genSPK u j =>
        unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthGenSPK
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hSlot : (spkBundleFlatIdx S u j == bIdx) = true
        · have hany := spkBundles_any_of_hasFiredM5Spk S bIdx s hF u j hSlot
          simp [hany]
        · cases s.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases s.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
            | none => rfl
            | some _ => simp [hSlot]
          · rfl
      | _ => rfl
    · cases q with
      | genSPK u j =>
        unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthGenSPK
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
        by_cases hSlot : (spkBundleFlatIdx S u j == bIdx) = true
        · cases s.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases s.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
            | none => exact Or.inl (fun _ => rfl)
            | some _ =>
              dsimp only
              refine Or.inr ⟨fun obs' => ?_, fun vSk x hx => ?_⟩
              · simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                  StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc]
              · simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                  StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc,
                  MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                rcases hx with ⟨_, _, _, _, _, _, rfl⟩
                exact ⟨u, j, beq_iff_eq.mp hSlot, by simp⟩
          · exact Or.inl (fun _ => rfl)
        · refine Or.inl (fun vSk => ?_)
          cases s.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases s.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
            | none => rfl
            | some _ => simp [hSlot]
          · rfl
      | _ => exact Or.inl (fun _ => rfl)
  have hPreU : ∀ secb : Bool,
      𝒟[sampleScalar32 >>= fun uSk =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) none S P) A.run).run
            (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TracePreImpl uIdx bIdx none none S P) A.run).run
            (AuthM5G4TraceState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] := by
    intro secb
    refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 (hasFiredM5Prin S uIdx)
      (pqxdhAuthM5G4TracePreImpl uIdx bIdx none none S P)
      (fun uSk => pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) none S P)
      (fun q s hF => ⟨?_, fun x hx =>
        (authM5G4TracePreStep_preserves_hasFired uIdx bIdx none none P q s x hx).2 uIdx hF⟩)
      (fun q s _ => ?_) A.run (AuthM5G4TraceState.empty S secb) (fun x => obs (secb, x.1, x.2))
    · intro uSk
      cases q with
      | initPrin u =>
        unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthInitPrin1Key
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and]
        by_cases hSlot : (u.val == uIdx) = true
        · have hany : s.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = true := by
            unfold hasFiredM5Prin at hF; rw [beq_iff_eq.mp hSlot]; exact hF
          simp [hany]
        · cases s.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) <;> simp [hSlot]
      | _ => rfl
    · cases q with
      | initPrin u =>
        unfold pqxdhAuthM5G4TracePreImpl authM5G4TracePreStep fgPreAuthInitPrin1Key
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and]
        by_cases hSlot : (u.val == uIdx) = true
        · cases s.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine Or.inr ⟨fun obs' => ?_, fun uSk x hx => ?_⟩
            · simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc]
            · simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind,
                support_pure, Set.mem_singleton_iff] at hx
              subst hx; unfold hasFiredM5Prin; simp [beq_iff_eq.mp hSlot]
          · exact Or.inl (fun _ => rfl)
        · refine Or.inl (fun uSk => ?_)
          cases s.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) <;> simp [hSlot]
      | _ => exact Or.inl (fun _ => rfl)
  have hSwap1 :
      𝒟[do
        let uSk ← sampleScalar32
        let vSk ← sampleScalar32
        let secb ← $ᵗ Bool
        let (b', finalTr) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P) A.run).run
            (AuthM5G4TraceState.empty S secb)
        obs (secb, b', finalTr)] =
      𝒟[do
        let secb ← $ᵗ Bool
        let uSk ← sampleScalar32
        let vSk ← sampleScalar32
        let (b', finalTr) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P) A.run).run
            (AuthM5G4TraceState.empty S secb)
        obs (secb, b', finalTr)] := by
    have hIn : ∀ uSk : Bytes,
        𝒟[do
          let vSk ← sampleScalar32
          let secb ← $ᵗ Bool
          let (b', finalTr) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (AuthM5G4TraceState S) ProbComp) +
            pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P) A.run).run
              (AuthM5G4TraceState.empty S secb)
          obs (secb, b', finalTr)] =
        𝒟[do
          let secb ← $ᵗ Bool
          let vSk ← sampleScalar32
          let (b', finalTr) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
              (StateT (AuthM5G4TraceState S) ProbComp) +
            pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P) A.run).run
              (AuthM5G4TraceState.empty S secb)
          obs (secb, b', finalTr)] :=
      fun uSk => OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _
    rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun uSk _ => hIn uSk)]
    exact OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _
  rw [hSwap1]
  unfold runAuthM5G4Trace
  simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  have hStepV := OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _
    (fun uSk _ => hPreV (some uSk) secb)
  rw [hStepV, hPreU secb]
  have hImplEq : pqxdhAuthM5G4TracePreImpl uIdx bIdx none none S P = pqxdhAuthM5G4TraceImpl S P := by
    funext q; unfold pqxdhAuthM5G4TracePreImpl pqxdhAuthM5G4TraceImpl
    congr 1; funext tr; exact authM5G4TracePreStep_none_none uIdx bIdx S P q tr
  rw [hImplEq]

/-! ## Shallow one-key `GapDhWithSign` simulator for `.g4_fn` (`fgAuth1KeyGapDhRecvAdv`) -/

/-- Simulator state for `fgAuth1KeyGapDhRecvAdv` (Case A on `.g4_fn`, `checkAuth = false`). -/
structure FgAuthM5RecvSimState (S : Setup) where
  sim           : FgAuthSimState S
  idealSessions : List (IdealAuthSession S) := []
  sendRecs      : List (Nat × Bytes) := []
  sigBudget     : ℕ

@[expose] def FgAuthM5RecvSimState.empty (S : Setup) (secb : Bool) : FgAuthM5RecvSimState S :=
  { sim := FgAuthSimState.empty S secb, sigBudget := min S.N_spk_tot S.N_recv }

/-- `GdhSimSpec` non-ideal/ideal `.g4_fn` `send` step (zero `fgPatch`/`fgRootPatch` calls on ideal
sends; records `(u.val, bundle.spkB)` in `sendRecs` on non-ideal sends before `spqrInitSend`). -/
@[expose] def fgAuthM5RecvSendGdh (S : Setup) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if m0.length != m1.length then return (.noneResp, st)
  if base.usedSendSessions.contains sid then return (.noneResp, st)
  let some (_, uEntry) := base.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, st)
  let peerPrincipal? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.findHonestPrincipalPrim S base.principals bundle.ikB)
  let isFreshPeer : Bool := match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then return (.noneResp, st)
  let koskOk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.koskBundleOkPrim S base.principals base.spkBundles base.opkEntries
      st.sim.advKeyPows bundle)
  if !koskOk then return (.noneResp, st)
  let ekASk ← unifGdh sampleScalar32
  let kemCoins ← unifGdh sampleCoins32
  let ephASk ← unifGdh sampleScalar32
  let spqrCoins ← unifGdh sampleCoins32
  let sigPkB ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.resolveSigPkPrim S base.principals bundle.ikB)
  let v1 ← primGdhQ (.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig)
  let v2 ← primGdhQ (.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig)
  if !(v1 && v2) then return (.noneResp, st)
  let some (ss, kemCt) ← primGdhQ (.kemEncaps bundle.pqspkB kemCoins)
    | return (.noneResp, st)
  let ekAPk ← primGdhQ (.x25519Base ekASk)
  let ephAPk ← primGdhQ (.x25519Base ephASk)
  let (spkHon, _opkHon, pqspkHon) ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (AuthSubHops1to3.checkBundleProvenanceExactPrim S base.principals base.spkBundles
      base.opkEntries bundle)
  let spkHonIdeal ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (AuthSubHops1to3.checkBundleSpkHonIdealPrim S base.principals base.spkBundles bundle)
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let msgPlain := if isFreshPeer then (if base.secb then m1 else m0) else m0
  if isIdealSend then
    let drKey ← unifGdh sampleDRKey96
    let rk1 ← unifGdh sampleBytes32
    let ck1_0 ← unifGdh sampleBytes32
    let mkSeed ← unifGdh sampleBytes32
    let ck1_1 ← unifGdh sampleBytes32
    let some (_pqrStA, spqrSalt?, pqRatchetMsg) ← primGdhQ (.spqrInitSend drKey.pqrKey spqrCoins)
      | return (.noneResp, st)
    let deriveMessageKeys ← unifGdh sampleMessageKeys80
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt ← primGdhQ (.aeadEnc deriveMessageKeys ad msgPlain)
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let wireMsg : PreKeyMsg := {
      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
    let sessEntry : AuthInitiatorEntry S := {
      sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
      spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
      ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
      challenged := isFreshPeer && (m0 != m1) }
    let idealEntry : IdealAuthSession S := {
      sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bundle.pqspkB
      kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg
      ad := ad, aeadCt := aeadCt, msgPlain := msgPlain, drKey := drKey, rk1 := rk1, ck1_0 := ck1_0
      mkSeed := mkSeed, ck1_1 := ck1_1, deriveMessageKeys := deriveMessageKeys }
    let base' : AuthState S := { base with
      sessions := sessEntry :: base.sessions
      usedSendSessions := sid :: base.usedSendSessions }
    let st' : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with base := base' }, idealSessions := idealEntry :: st.idealSessions }
    if peerPrincipal?.isSome then
      return (.sendFreshResp wireMsg, st')
    else
      return (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')
  else
    let sendRecs' := (u.val, bundle.spkB) :: st.sendRecs
    let spkSk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
      (lookupSpkSkPrim S base.spkBundles st.sim.advKeyPows bundle.spkB)
    let pos1 ← computeTwoSideOrPairPos uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
    let pos2 ← computeTwoSideOrPairPos ekASk [] ekAPk bundle.ikB
    let pos3 ← computeTwoSideOrPairPos ekASk [] ekAPk bundle.spkB
    let pos4? ← computeOptPos ekASk ekAPk (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk)))
    let (drKey, fgL') ← fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let dhRatchet ← primGdhQ (.x25519 ephASk bundle.spkB)
    let posRatchet ← mkSecretPos dhRatchet
    let ((rk1, ck1_0), fgRootL') ← fgRootPatch maxLen drKey.rootKey posRatchet st.sim.fgRootL
    let mkSeed ← primGdhQ (.chainKdfSeed ck1_0)
    let ck1_1 ← primGdhQ (.chainKdfNext ck1_0)
    let some (_pqrStA, spqrSalt?, pqRatchetMsg) ← primGdhQ (.spqrInitSend drKey.pqrKey spqrCoins)
      | return (.noneResp,
          { st with sim := { st.sim with fgL := fgL', fgRootL := fgRootL' }, sendRecs := sendRecs' })
    let deriveMessageKeys ← primGdhQ (.deriveMsgKeys mkSeed spqrSalt?)
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt ← primGdhQ (.aeadEnc deriveMessageKeys ad msgPlain)
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let wireMsg : PreKeyMsg := {
      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
    let sessEntry : AuthInitiatorEntry S := {
      sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
      spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
      ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
      challenged := isFreshPeer && (m0 != m1) }
    let base' : AuthState S := { base with
      sessions := sessEntry :: base.sessions
      usedSendSessions := sid :: base.usedSendSessions }
    let st' : FgAuthM5RecvSimState S :=
      { st with
        sim := { st.sim with base := base', fgL := fgL', fgRootL := fgRootL' }
        sendRecs := sendRecs' }
    if peerPrincipal?.isSome then
      return (.sendFreshResp wireMsg, st')
    else
      return (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')

/-- Non-ideal `.g4_fn` decryption finish for `recvOPK`/`recvNoOPK` in `GdhSimSpec` (factored out
of `do`-notation to avoid Lean 4 nested-`match` elaboration quirks). -/
@[expose] def fgAuthM5RecvFinishNonIdealGdh (S : Setup)
    (msg : PreKeyMsg) (ad : Bytes) (updBase : AuthState S → AuthState S)
    (dk : DRKey) (rk1 ck1_0 : Bytes)
    (senderPrincipal? : Option (Nat × PrincipalEntry))
    (stP : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) :=
  primGdhQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
  primGdhQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
  primGdhQ (.spqrInitRecv dk.pqrKey msg.pqRatchetMsg) >>= fun (spqr? : Option (Bytes × Option Bytes)) =>
  match spqr? with
  | none => pure (.noneResp, stP)
  | some (_, spqrSalt?) =>
    primGdhQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
    primGdhQ (.aeadDec mk ad msg.aeadCt) >>= fun (pt? : Option Bytes) =>
    match pt? with
    | none => pure (.noneResp, stP)
    | some pt =>
      let st' : FgAuthM5RecvSimState S :=
        { stP with sim := { stP.sim with base := updBase stP.sim.base } }
      match senderPrincipal? with
      | some _ => pure (.recvHonestResp, st')
      | none   => pure (.recvUnfreshResp dk rk1 ck1_1 pt, st')

/-- Shared `.g4_fn` finish for `recvOPK`/`recvNoOPK` in `GdhSimSpec`. -/
@[expose] def fgAuthM5RecvFinishGdh (S : Setup) (maxLen : ℕ)
    (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS)
    (updBase : AuthState S → AuthState S)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let matchedSess? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.findMPrim
      (AuthSubHops1to3.matchIdealAuthHandshakePrim kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk
        msg.hdr)
      (st.idealSessions.take S.N_send_tot))
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    let pEph1 ← primGdhQ (.pow8 msg.ephAPk)
    let pEph2 ← primGdhQ (.pow8 s.ephAPk)
    if pEph1 != pEph2 then
      return (.noneResp, st)
    else
      let spqr? ← primGdhQ (.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg)
      match spqr? with
      | none => return (.noneResp, st)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
          let senderPrincipal? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
            (FgGapDh.findHonestPrincipalPrim S st.sim.base.principals msg.hdr.ikAPk)
          let st' := { st with sim := { st.sim with base := updBase st.sim.base } }
          match senderPrincipal? with
          | some _ => return (.recvHonestResp, st')
          | none   => return (.recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain, st')
        else
          return (.noneResp, st)
  | none =>
    let pos1 ← computeTwoSideOrPairPos [] bEntry.spkSk msg.hdr.ikAPk bEntry.spkPk
    let pos2 ← computeTwoSideOrPairPos [] kEntry.secIKA0 msg.hdr.ekAPk kEntry.ikAPk
    let pos3 ← computeTwoSideOrPairPos [] bEntry.spkSk msg.hdr.ekAPk bEntry.spkPk
    let dkL ← fgPatch maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let posRatchet ← computeTwoSideOrPairPos [] bEntry.spkSk msg.ephAPk bEntry.spkPk
    let rkOut ← fgRootPatch maxLen dkL.1.rootKey posRatchet st.sim.fgRootL
    let stP : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with fgL := dkL.2, fgRootL := rkOut.2 } }
    let senderPrincipal? ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
      (FgGapDh.findHonestPrincipalPrim S st.sim.base.principals msg.hdr.ikAPk)
    let isUncorr : Bool := match senderPrincipal? with
      | some (_, sEntry) => !sEntry.corrupted
      | none             => false
    if isUncorr then
      return (.noneResp, stP)
    else
      fgAuthM5RecvFinishNonIdealGdh S msg ad updBase dkL.1 rkOut.1.1 rkOut.1.2 senderPrincipal? stP

@[expose] def fgAuthM5RecvOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if base.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, st)
  let senderOk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.koskSenderOkPrim S base.principals st.sim.advKeyPows msg.hdr.ikAPk)
  if !senderOk then return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let some (_, oEntry) := base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
    | return (.noneResp, st)
  if oEntry.consumed then return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  let canon ← primGdhQ (.isCanonical msg.hdr.ekAPk)
  let canonEph ← primGdhQ (.isCanonical msg.ephAPk)
  if !replayOk || !canon || !canonEph then return (.noneResp, st)
  let some ss ← primGdhQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt)
    | return (.noneResp, st)
  let pos4 ← computeTwoSideOrPairPos [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk
  let opks' := base.opkEntries.map (fun (idx, e) =>
    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry (some oEntry.opkPk) ss (some pos4)
    (fun b => { b with
      opkEntries := opks', usedRecvOPK := (k.val, j.val, o.val) :: b.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }) st

@[expose] def fgAuthM5RecvNoOPKGdh (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == none &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if base.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, st)
  let senderOk ← FgGapDh.embedPrim (spec := gapDhOracleSpec)
    (FgGapDh.koskSenderOkPrim S base.principals st.sim.advKeyPows msg.hdr.ikAPk)
  if !senderOk then return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  let canon ← primGdhQ (.isCanonical msg.hdr.ekAPk)
  let canonEph ← primGdhQ (.isCanonical msg.ephAPk)
  if !replayOk || !canon || !canonEph then return (.noneResp, st)
  let some ss ← primGdhQ (.kemDecaps bEntry.pqspkSk msg.hdr.kemCt)
    | return (.noneResp, st)
  fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry none ss none
    (fun b => { b with
      usedRecvNoOPK := (k.val, j.val, l.val) :: b.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }) st

@[expose] def fgAuthM5RecvStep (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S) :=
  match q with
  | .initPrin u => do
    let (resp, st1) ← fgAuthInitPrin1KeyGdh true uIdx U u ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .genSPK u j => do
    let (resp, st1) ← fgAuthGenSPK1KeyGdh true uIdx true uIdx bIdx S maxLen U V u j
      ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, st)
    else liftGdhToSign (fgAuthM5RecvSendGdh S maxLen (.sendOPK u i) u bundle m0 m1 st)
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, st)
    else liftGdhToSign (fgAuthM5RecvSendGdh S maxLen (.sendNoOPK u i) u bundle m0 m1 st)
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: st.sim.respRecs
      else st.sim.respRecs
    liftGdhToSign (fgAuthM5RecvOPKGdh S maxLen k j o msg
      { st with sim := { st.sim with respRecs := respRecs' } })
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: st.sim.respRecs
      else st.sim.respRecs
    liftGdhToSign (fgAuthM5RecvNoOPKGdh S maxLen k j l msg
      { st with sim := { st.sim with respRecs := respRecs' } })
  | q_other => do
    let (resp, sim') ← liftGdhToSign (fgAuthStep true uIdx bIdx S maxLen U V q_other st.sim)
    return (resp, { st with sim := sim' })

@[expose] def fgAuthM5RecvStepHalt (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S) :=
  if isTargetPrinCorrupted uIdx st.sim then
    return (.noneResp, st)
  else
    fgAuthM5RecvStep uIdx bIdx S maxLen U V q st

@[expose] def initSendRecDh1CandWithPowsGdh
    (principals : List (Nat × PrincipalEntry))
    (spkPows advKeyPows : List (Bytes × Bytes))
    (rec : Nat × Bytes) : OracleComp GdhSimSpec Bytes := do
  let wSpk ← primGdhQ (.pow8 rec.2)
  let spkSk := lookupAuthSpkSkFromPows spkPows advKeyPows wSpk
  let ikAPk := lookupSenderIkPk principals rec.1
  primGdhQ (.x25519 spkSk ikAPk)

/-- 4-clause CDH extractor for `fgAuth1KeyGapDhRecvAdv`: checks `advKeyPows` modulo `pow8` first
(0 DDH queries, 2 prim queries), then `advRoLog`, `sendRecs`, and `respRecs`. -/
@[expose] def extractCdhFromAuthM5Recv (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) : OracleComp GdhSimSpec Bytes := do
  let powU ← primGdhQ (.pow8 U)
  match (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == powU) with
  | some (sk, _) => primGdhQ (.x25519 sk V)
  | none =>
    match ← findMGdh (fun z => ddhGdhQ U V z)
        ((st.sim.advRoLog.take maxLen).map FgGapDh.extractDh1) with
    | some z => return z
    | none =>
      let spkPows ← spkPowsGdh (st.sim.base.spkBundles.take S.N_dh)
      match ← findMapMGdh
          (initSendRecDh1CandWithPowsGdh st.sim.base.principals spkPows st.sim.advKeyPows) U V
          (st.sendRecs.take S.N_dh) with
      | some z => return z
      | none =>
        match ← findMapMGdh (respAuthDh1CandGdh S st.sim.base.spkBundles) U V
            (st.sim.respRecs.take S.N_sess_tot) with
        | some z => return z
        | none   => return List.replicate 32 0

@[expose] def fgAuthM5RecvGapDhRunAt (uIdx bIdx : ℕ) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) : OracleComp GdhSignSimSpec Bytes := do
  let secb ← unifGdhSign ($ᵗ Bool)
  let initSt := FgAuthM5RecvSimState.empty S secb
  let (_, finalSt) ← runWithGdhSignStep
    (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) A.1.run initSt
  liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V finalSt)

@[expose] def fgAuth1KeyGapDhRecvAdvAt (uIdx bIdx : ℕ) (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

/-- Case-A (`DH1`-only) one-key `Auth` `GapDhWithSign` mixture reduction on `.g4_fn`. -/
@[expose] def fgAuth1KeyGapDhRecvAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := do
    let (uIdx, bIdx) ← unifGdhSign (sampleIndexRange2 S.N_id S.N_spk_tot)
    fgAuthM5RecvGapDhRunAt uIdx bIdx S b A U V
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

/-! ## Signing query bound and 2D index decomposition for `fgAuth1KeyGapDhRecvAdv` -/

private theorem m5SigQb_step (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    ∃ k ≤ st.sigBudget,
      IsQueryBoundP (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V q st)
        (fun q => isSigChalQuery q = true) (2 * k) ∧
      ∀ x ∈ support (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V q st),
        x.2.sigBudget ≤ st.sigBudget - k := by
  have hPure : ∀ (r : AuthResponse),
      ∃ k ≤ st.sigBudget,
        IsQueryBoundP (pure (r, st) : OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S))
          (fun q => isSigChalQuery q = true) (2 * k) ∧
        ∀ x ∈ support (pure (r, st) : OracleComp GdhSignSimSpec (AuthResponse × FgAuthM5RecvSimState S)),
          x.2.sigBudget ≤ st.sigBudget - k := fun r =>
    ⟨0, Nat.zero_le _, isQueryBoundP_pure _ _ 0, fun x hx => by
      simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; dsimp only; omega⟩
  have hIf2 : ∀ {α : Type} (c : Bool) (m1 m2 : OracleComp GdhSimSpec α) (y : α),
      y ∈ support (if c then m1 else m2) → (c = true ∧ y ∈ support m1) ∨ (c = false ∧ y ∈ support m2) := by
    intro _ c _ _ _ hy; cases c with | true => exact Or.inl ⟨rfl, hy⟩ | false => exact Or.inr ⟨rfl, hy⟩
  have hLift : ∀ (m : OracleComp GdhSimSpec (AuthResponse × FgAuthM5RecvSimState S)),
      (∀ x ∈ support m, x.2.sigBudget = st.sigBudget) →
      ∃ k ≤ st.sigBudget,
        IsQueryBoundP (liftGdhToSign m) (fun q => isSigChalQuery q = true) (2 * k) ∧
        ∀ x ∈ support (liftGdhToSign m), x.2.sigBudget ≤ st.sigBudget - k := by
    intro m hm
    refine ⟨0, Nat.zero_le _, isQueryBoundP_liftGdhToSign_sig m 0, fun x hx => ?_⟩
    have hSub : ∀ {α : Type} (c : OracleComp GdhSimSpec α) (y : α),
        y ∈ support (liftGdhToSign c) → y ∈ support c := by
      intro α c; induction c using OracleComp.inductionOn with
      | pure a => intro _ hy; exact hy
      | query_bind q k ih =>
        intro y hy
        cases q <;> (
          simp only [liftGdhToSign, OracleComp.construct_query_bind, MonadAttach.mem_support_bind] at hy ⊢
          rcases hy with ⟨u, _, hy'⟩; exact ⟨u, by simp, ih u y hy'⟩)
    rw [hm x (hSub m x hx)]; omega
  have hSendBudget : ∀ sid u bundle m0 m1 (s : FgAuthM5RecvSimState S) x,
      x ∈ support (fgAuthM5RecvSendGdh S maxLen sid u bundle m0 m1 s) →
        x.2.sigBudget = s.sigBudget := by
    intro sid u bundle m0 m1 s x hx
    unfold fgAuthM5RecvSendGdh at hx; dsimp only at hx
    split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    cases hU : s.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rw [hU] at hx; simp at hx; subst hx; rfl
    | some _ =>
      rw [hU] at hx; dsimp only at hx; simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨_, _, hx⟩
      rcases hIf2 _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
      · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
      simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
      split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      simp only [MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩
      split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨enc?, _, hx⟩
      cases enc? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some _ =>
        simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, _, _, _, _, hx⟩
        rcases hIf2 _ _ _ _ hx with ⟨_, hx⟩ | ⟨_, hx⟩
        · simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, _, _, _, _, _, _, sp?, _, hx⟩
          cases sp? with
          | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
          | some _ =>
            simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, hx⟩
            rcases hIf2 _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, h1⟩ <;> (simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl)
        · simp only [MonadAttach.mem_support_bind] at hx
          rcases hx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sp?, _, hx⟩
          cases sp? with
          | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
          | some _ =>
            simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, hx⟩
            rcases hIf2 _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, h1⟩ <;> (simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl)
  have hFinRecvBudget : ∀ msg kE bE opkPk? ss pos4? updB (s : FgAuthM5RecvSimState S) x,
      x ∈ support (fgAuthM5RecvFinishGdh S maxLen msg kE bE opkPk? ss pos4? updB s) →
        x.2.sigBudget = s.sigBudget := by
    intro msg kE bE opkPk? ss pos4? updB s x hx
    unfold fgAuthM5RecvFinishGdh at hx; dsimp only at hx
    simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨m?, _, hx⟩
    cases m? with
    | some _ =>
      simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, hx⟩
      rcases hIf2 _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
      · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
      simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨sp?, _, hx⟩
      cases sp? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some _ =>
        rcases hIf2 _ _ _ _ hx with ⟨_, hx⟩ | ⟨_, h1⟩
        · simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨sP, _, hx⟩
          cases sP <;> (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
        · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
    | none =>
      simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, sP, _, hx⟩
      rcases hIf2 _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
      · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
      unfold fgAuthM5RecvFinishNonIdealGdh at hx
      simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, sp?, _, hx⟩
      cases sp? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some _ =>
        simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, pt?, _, hx⟩
        cases pt? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some _ => cases sP <;> (simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl)
  unfold fgAuthM5RecvStepHalt
  by_cases hC : isTargetPrinCorrupted uIdx st.sim = true
  · simp only [hC, ↓reduceIte]; exact hPure .noneResp
  · simp only [hC, Bool.false_eq_true, ↓reduceIte]; unfold fgAuthM5RecvStep
    cases q with
    | initPrin u =>
      rcases authSigBudgetStepInv_fgAuthInitPrin1KeyGdh true uIdx U u ⟨st.sim, st.sigBudget⟩ with ⟨k, hk, hQb, hSup⟩
      exact ⟨k, hk, (isQueryBoundP_bind hQb (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega), fun x hx => by
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨y, hy, rfl⟩; exact hSup y hy⟩
    | genSPK u j =>
      rcases authSigBudgetStepInv_fgAuthGenSPK1KeyGdh true uIdx true uIdx bIdx S maxLen U V u j ⟨st.sim,
          st.sigBudget⟩ with ⟨k, hk, hQb, hSup⟩
      exact ⟨k, hk, (isQueryBoundP_bind hQb (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega), fun x hx => by
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨y, hy, rfl⟩; exact hSup y hy⟩
    | sendOPK u i bundle m0 m1 =>
      by_cases hOpt : bundle.opkB?.isNone = true
      · simp only [hOpt, ↓reduceIte]; exact hPure .noneResp
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hLift _ (hSendBudget (.sendOPK u i) u bundle m0 m1 st)
    | sendNoOPK u i bundle m0 m1 =>
      by_cases hOpt : bundle.opkB?.isSome = true
      · simp only [hOpt, ↓reduceIte]; exact hPure .noneResp
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hLift _ (hSendBudget (.sendNoOPK u i) u bundle m0 m1 st)
    | recvOPK k j o msg =>
      have hRecvOPK : ∀ (s : FgAuthM5RecvSimState S) x,
          x ∈ support (fgAuthM5RecvOPKGdh S maxLen k j o msg s) → x.2.sigBudget = s.sigBudget := by
        intro s x hx
        unfold fgAuthM5RecvOPKGdh at hx; dsimp only at hx
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        split at hx; · simp at hx; subst hx; rfl
        cases h1 : s.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => rw [h1] at hx; simp at hx; subst hx; rfl
        | some _ =>
          rw [h1] at hx
          cases h2 : s.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => rw [h2] at hx; simp at hx; subst hx; rfl
          | some _ =>
            rw [h2] at hx
            cases h3 : s.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => rw [h3] at hx; simp at hx; subst hx; rfl
            | some _ =>
              rw [h3] at hx; dsimp only at hx
              split at hx; · simp at hx; subst hx; rfl
              simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, hx⟩
              split at hx; · simp at hx; subst hx; rfl
              simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨ss?, _, hx⟩
              cases ss? with
              | none => simp at hx; subst hx; rfl
              | some _ =>
                simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
                exact hFinRecvBudget _ _ _ _ _ _ _ s x hx
      exact hLift _ (hRecvOPK _)
    | recvNoOPK k j l msg =>
      have hRecvNoOPK : ∀ (s : FgAuthM5RecvSimState S) x,
          x ∈ support (fgAuthM5RecvNoOPKGdh S maxLen k j l msg s) → x.2.sigBudget = s.sigBudget := by
        intro s x hx
        unfold fgAuthM5RecvNoOPKGdh at hx; dsimp only at hx
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
        split at hx; · simp at hx; subst hx; rfl
        cases h1 : s.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
        | none => rw [h1] at hx; simp at hx; subst hx; rfl
        | some _ =>
          rw [h1] at hx
          cases h2 : s.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
          | none => rw [h2] at hx; simp at hx; subst hx; rfl
          | some _ =>
            rw [h2] at hx; dsimp only at hx
            simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, hx⟩
            split at hx; · simp at hx; subst hx; rfl
            simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨ss?, _, hx⟩
            cases ss? with
            | none => simp at hx; subst hx; rfl
            | some _ => exact hFinRecvBudget _ _ _ _ _ _ _ s x hx
      exact hLift _ (hRecvNoOPK _)
    | corruptIK _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
      exact ⟨0, Nat.zero_le _, (isQueryBoundP_bind (isQueryBoundP_liftGdhToSign_sig _ 0)
          (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega),
        fun x hx => by
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, rfl⟩; dsimp only; omega⟩

theorem isQueryBoundP_fgAuth1KeyGapDhRecvAdv_sig (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (U V : Bytes) :
    IsQueryBoundP ((fgAuth1KeyGapDhRecvAdv S b A).run U V)
      (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := by
  have hRun : ∀ uIdx bIdx {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (st : FgAuthM5RecvSimState S),
      IsQueryBoundP (runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V) oa st)
        (fun q => isSigChalQuery q = true) (2 * st.sigBudget) := by
    intro uIdx bIdx α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro st; exact isQueryBoundP_pure _ _ _
    | query_bind q k ih =>
      intro st
      rcases q with uq | gq
      · have hB := isQueryBoundP_bind (isQueryBoundP_unifGdhSign_sig ($ᵗ Fin (uq + 1)) 0)
          (fun u _ => (ih u st : IsQueryBoundP _ _ (2 * st.sigBudget)))
        exact hB.mono (by omega)
      · rcases m5SigQb_step uIdx bIdx S b.q_total U V gq st with ⟨c, hc, hStep, hSup⟩
        have hCont : ∀ x ∈ support (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V gq st),
            IsQueryBoundP (runWithGdhSignStep (fgAuthM5RecvStepHalt uIdx bIdx S b.q_total U V)
              (k x.1) x.2) (fun q => isSigChalQuery q = true) (2 * (st.sigBudget - c)) :=
          fun x hx => (ih x.1 x.2).mono (by have := hSup x hx; omega)
        have hB := isQueryBoundP_bind hStep hCont
        exact hB.mono (by omega)
  unfold fgAuth1KeyGapDhRecvAdv fgAuthM5RecvGapDhRunAt
  have hInner : ∀ (p : ℕ × ℕ) (secb : Bool),
      IsQueryBoundP
        (do
          let res ← runWithGdhSignStep (fgAuthM5RecvStepHalt p.1 p.2 S b.q_total U V)
            A.1.run (FgAuthM5RecvSimState.empty S secb)
          liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V res.2))
        (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := fun p secb => by
    have h1 := hRun p.1 p.2 A.1.run (FgAuthM5RecvSimState.empty S secb)
    have h2 : ∀ res ∈ support (runWithGdhSignStep (fgAuthM5RecvStepHalt p.1 p.2 S b.q_total U V)
        A.1.run (FgAuthM5RecvSimState.empty S secb)),
        IsQueryBoundP (liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V res.2))
          (fun q => isSigChalQuery q = true) 0 := fun res _ => isQueryBoundP_liftGdhToSign_sig _ 0
    exact (isQueryBoundP_bind h1 h2).mono (by simp [FgAuthM5RecvSimState.empty])
  have hMid : ∀ (p : ℕ × ℕ),
      IsQueryBoundP
        (do
          let secb ← unifGdhSign ($ᵗ Bool)
          let res ← runWithGdhSignStep (fgAuthM5RecvStepHalt p.1 p.2 S b.q_total U V)
            A.1.run (FgAuthM5RecvSimState.empty S secb)
          liftGdhToSign (extractCdhFromAuthM5Recv S b.q_total U V res.2))
        (fun q => isSigChalQuery q = true) (2 * min S.N_spk_tot S.N_recv) := fun p =>
    (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_sig ($ᵗ Bool) 0) (fun secb _ => hInner p secb)).mono (by omega)
  exact (isQueryBoundP_bind (isQueryBoundP_unifGdhSign_sig (sampleIndexRange2 S.N_id S.N_spk_tot) 0)
    (fun p _ => hMid p)).mono (by omega)

theorem evalDist_gapDhWithSignExp_fgAuth1KeyGapDhRecvAdv_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdv S b A)] =
    𝒟[sampleIndexRange2 S.N_id S.N_spk_tot >>= fun p =>
        gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt p.1 p.2 S b A)] := by
  have hStep1 :
      gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdv S b A) =
      (do
        let u ← sampleScalar32
        let v ← sampleScalar32
        let p ← sampleIndexRange2 S.N_id S.N_spk_tot
        let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
          (fgAuthM5RecvGapDhRunAt p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v))
        return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) := by
    unfold gapDhWithSignExp fgAuth1KeyGapDhRecvAdv
    congr 1; funext u; congr 1; funext v
    change (simulateQ (gapDhWithSignFullImpl P u ddh)
        (unifGdhSign (sampleIndexRange2 S.N_id S.N_spk_tot) >>= fun p =>
          fgAuthM5RecvGapDhRunAt p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v)) >>=
      fun Z => pure (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) = _
    rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  rw [hStep1]
  have hSwap1 :
      𝒟[do
        let u ← sampleScalar32
        let v ← sampleScalar32
        let p ← sampleIndexRange2 S.N_id S.N_spk_tot
        let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
          (fgAuthM5RecvGapDhRunAt p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v))
        return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))] =
      𝒟[do
        let u ← sampleScalar32
        let p ← sampleIndexRange2 S.N_id S.N_spk_tot
        let v ← sampleScalar32
        let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
          (fgAuthM5RecvGapDhRunAt p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v))
        return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))] := by
    refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun u _ => ?_)
    exact OracleComp.evalDist_bind_bind_swap sampleScalar32
      (sampleIndexRange2 S.N_id S.N_spk_tot) _
  rw [hSwap1, OracleComp.evalDist_bind_bind_swap sampleScalar32
    (sampleIndexRange2 S.N_id S.N_spk_tot)]
  refine OracleComp.evalDist_bind_congr_of_support
    (sampleIndexRange2 S.N_id S.N_spk_tot) _ _ (fun _ _ => rfl)

theorem sum_gapDhWithSign_fgAuth1KeyGapDhRecvAdv_eq (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (∑ u ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
      GapDhWithSignReal P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt u bIdx S b A)) =
    (S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
      GapDhWithSignReal P ddh pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
  have hExp := evalDist_gapDhWithSignExp_fgAuth1KeyGapDhRecvAdv_eq P ddh pow8 S b A
  have hDouble := mul_toReal_sampleIndexRange2_bind_eq_double_sum_fg S.N_id S.N_spk_tot
    (fun u bIdx => gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt u bIdx S b A))
  unfold GapDhWithSignReal GapDhWithSign
  rw [hExp, ← hDouble]; push_cast; ring

/-! ## Pure unfolding of `fgAuthM5RecvStepHalt` and `extractCdhFromAuthM5Recv` -/

@[expose] def pureExtractCdhFromAuthM5Recv (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) : Bytes :=
  let powU := P.pow8 U
  match (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == powU) with
  | some (sk, _) => P.x25519 sk V
  | none =>
    match ((st.sim.advRoLog.take maxLen).map extractDh1).find? (fun z => ddh U V z) with
    | some z => z
    | none =>
      match ((st.sendRecs.take S.N_dh).map
          (initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles
            st.sim.advKeyPows)).find? (fun z => ddh U V z) with
      | some z => z
      | none =>
        match ((st.sim.respRecs.take S.N_sess_tot).map
            (respAuthDh1Cand S P st.sim.base.spkBundles)).find? (fun z => ddh U V z) with
        | some z => z
        | none   => List.replicate 32 0

private theorem simulateQ_gapDhFullImpl_initSendRecDh1CandWithPowsGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes))
    (rec : Nat × Bytes) :
    simulateQ (gapDhFullImpl P ddh)
      (initSendRecDh1CandWithPowsGdh principals (spkPowsPure P (spkBundles.take S.N_dh))
        advKeyPows rec) =
      pure (initSendRecDh1Cand S P principals spkBundles advKeyPows rec) := by
  unfold initSendRecDh1CandWithPowsGdh initSendRecDh1Cand lookupAuthSpkSkTake
  simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_pow8,
    simulateQ_gapDhFullImpl_primGdhQ_x25519, pure_bind]
  rw [lookupAuthSpkSkFromPows_map_eq P advKeyPows (P.pow8 rec.2) (spkBundles.take S.N_dh)]

@[simp]
theorem simulateQ_gapDhFullImpl_extractCdhFromAuthM5Recv (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (U V : Bytes)
    (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh) (extractCdhFromAuthM5Recv S maxLen U V st) =
      pure (pureExtractCdhFromAuthM5Recv S P ddh maxLen U V st) := by
  unfold extractCdhFromAuthM5Recv pureExtractCdhFromAuthM5Recv
  rw [fgGapDh_extractDh1_eq, simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_pow8, pure_bind]
  dsimp only
  cases (st.sim.advKeyPows.take maxLen).find? (fun (_, wPk) => wPk == P.pow8 U) with
  | some kp =>
    rcases kp with ⟨sk, _⟩; simp only [simulateQ_gapDhFullImpl_primGdhQ_x25519]
  | none =>
    rw [simulateQ_bind,
        simulateQ_gapDhFullImpl_findMGdh P ddh (fun z => ddhGdhQ U V z) (fun z => ddh U V z)
          (fun z => simulateQ_gapDhFullImpl_ddhGdhQ P ddh U V z)
          ((st.sim.advRoLog.take maxLen).map extractDh1),
        pure_bind]
    cases ((st.sim.advRoLog.take maxLen).map extractDh1).find? (fun z => ddh U V z) with
    | some z => rfl
    | none =>
      rw [simulateQ_bind,
          simulateQ_gapDhFullImpl_spkPowsGdh P ddh (st.sim.base.spkBundles.take S.N_dh),
          pure_bind, simulateQ_bind,
          simulateQ_gapDhFullImpl_findMapMGdh P ddh
            (initSendRecDh1CandWithPowsGdh st.sim.base.principals
              (spkPowsPure P (st.sim.base.spkBundles.take S.N_dh)) st.sim.advKeyPows)
            (initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles
              st.sim.advKeyPows) U V
            (fun rec => simulateQ_gapDhFullImpl_initSendRecDh1CandWithPowsGdh S P ddh
              st.sim.base.principals st.sim.base.spkBundles st.sim.advKeyPows rec)
            (st.sendRecs.take S.N_dh),
          pure_bind]
      cases ((st.sendRecs.take S.N_dh).map
          (initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles
            st.sim.advKeyPows)).find? (fun z => ddh U V z) with
      | some z => rfl
      | none =>
        rw [simulateQ_bind,
            simulateQ_gapDhFullImpl_findMapMGdh P ddh
              (respAuthDh1CandGdh S st.sim.base.spkBundles)
              (respAuthDh1Cand S P st.sim.base.spkBundles) U V
              (fun r =>
                simulateQ_gapDhFullImpl_respAuthCandGdh S P ddh st.sim.base.spkBundles r.bKey
                  r.ikAPk)
              (st.sim.respRecs.take S.N_sess_tot),
            pure_bind]
        cases ((st.sim.respRecs.take S.N_sess_tot).map
            (respAuthDh1Cand S P st.sim.base.spkBundles)).find? (fun z => ddh U V z) <;> rfl

/-- Pure `ProbComp` counterpart of `fgAuthM5RecvSendGdh`. -/
private def fgAuthM5RecvSendPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if m0.length != m1.length then return (.noneResp, st)
  if base.usedSendSessions.contains sid then return (.noneResp, st)
  let some (_, uEntry) := base.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, st)
  let peerPrincipal? := findHonestPrincipal P (base.principals.take S.N_dh) bundle.ikB
  let isFreshPeer : Bool := match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then return (.noneResp, st)
  if !koskBundleOkTake S P base.principals base.spkBundles base.opkEntries st.sim.advKeyPows bundle then
    return (.noneResp, st)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P (base.principals.take S.N_dh) bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, st)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, st)
  let ekAPk := P.x25519Base ekASk
  let ephAPk := P.x25519Base ephASk
  let (spkHon, _opkHon, pqspkHon) :=
    checkBundleProvenanceExact P (base.principals.take S.N_dh) base.spkBundles
      (base.opkEntries.take S.N_dh) bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P (base.principals.take S.N_dh)
    (base.spkBundles.take S.N_dh) bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let msgPlain := if isFreshPeer then (if base.secb then m1 else m0) else m0
  if isIdealSend then
    let drKey ← sampleDRKey96
    let rk1 ← sampleBytes32
    let ck1_0 ← sampleBytes32
    let mkSeed ← sampleBytes32
    let ck1_1 ← sampleBytes32
    let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
      | return (.noneResp, st)
    let deriveMessageKeys ← sampleMessageKeys80
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let wireMsg : PreKeyMsg := {
      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
    let sessEntry : AuthInitiatorEntry S := {
      sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
      spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
      ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
      challenged := isFreshPeer && (m0 != m1) }
    let idealEntry : IdealAuthSession S := {
      sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := ekAPk, peerPqspkPk := bundle.pqspkB
      kemCt := kemCt, ephAPk := ephAPk, spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg
      ad := ad, aeadCt := aeadCt, msgPlain := msgPlain, drKey := drKey, rk1 := rk1, ck1_0 := ck1_0
      mkSeed := mkSeed, ck1_1 := ck1_1, deriveMessageKeys := deriveMessageKeys }
    let base' : AuthState S := { base with
      sessions := sessEntry :: base.sessions
      usedSendSessions := sid :: base.usedSendSessions }
    let st' : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with base := base' }, idealSessions := idealEntry :: st.idealSessions }
    if peerPrincipal?.isSome then
      return (.sendFreshResp wireMsg, st')
    else
      return (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')
  else
    let sendRecs' := (u.val, bundle.spkB) :: st.sendRecs
    let spkSk := lookupSpkSkTake S P base.spkBundles st.sim.advKeyPows bundle.spkB
    let pos1 := computeTwoSideOrPairPosPure P uEntry.secIKA0 spkSk uEntry.ikAPk bundle.spkB
    let pos2 := computeTwoSideOrPairPosPure P ekASk [] ekAPk bundle.ikB
    let pos3 := computeTwoSideOrPairPosPure P ekASk [] ekAPk bundle.spkB
    let pos4? := computeOptPosPure P ekASk ekAPk (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk)))
    let (drKey, fgL') ← fgPatchPure ddh maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let dhRatchet := P.x25519 ephASk bundle.spkB
    let posRatchet := mkSecretPosPure P dhRatchet
    let ((rk1, ck1_0), fgRootL') ← fgRootPatchPure ddh maxLen drKey.rootKey posRatchet st.sim.fgRootL
    let mkSeed := P.chainKdfSeed ck1_0
    let ck1_1 := P.chainKdfNext ck1_0
    let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
      | return (.noneResp,
          { st with sim := { st.sim with fgL := fgL', fgRootL := fgRootL' }, sendRecs := sendRecs' })
    let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId
      opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
    let wireMsg : PreKeyMsg := {
      hdr := hdr, ephAPk := ephAPk, pqRatchetMsg := pqRatchetMsg, aeadCt := aeadCt }
    let sessEntry : AuthInitiatorEntry S := {
      sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB
      spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon
      ekASk := ekASk, ephASk := ephASk, fresh := isFreshPeer
      challenged := isFreshPeer && (m0 != m1) }
    let base' : AuthState S := { base with
      sessions := sessEntry :: base.sessions
      usedSendSessions := sid :: base.usedSendSessions }
    let st' : FgAuthM5RecvSimState S :=
      { st with
        sim := { st.sim with base := base', fgL := fgL', fgRootL := fgRootL' }
        sendRecs := sendRecs' }
    if peerPrincipal?.isSome then
      return (.sendFreshResp wireMsg, st')
    else
      return (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, st')

/-- Pure `ProbComp` counterpart of `fgAuthM5RecvFinishGdh`. -/
private def fgAuthM5RecvFinishPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS)
    (updBase : AuthState S → AuthState S)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let matchedSess? := (st.idealSessions.take S.N_send_tot).find?
    (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    if P.pow8 msg.ephAPk != P.pow8 s.ephAPk then
      return (.noneResp, st)
    else
      match P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => return (.noneResp, st)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
          let senderPrincipal? :=
            findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk
          let st' := { st with sim := { st.sim with base := updBase st.sim.base } }
          match senderPrincipal? with
          | some _ => return (.recvHonestResp, st')
          | none   => return (.recvUnfreshResp s.drKey s.rk1 s.ck1_1 s.msgPlain, st')
        else
          return (.noneResp, st)
  | none =>
    let pos1 := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.hdr.ikAPk bEntry.spkPk
    let pos2 := computeTwoSideOrPairPosPure P [] kEntry.secIKA0 msg.hdr.ekAPk kEntry.ikAPk
    let pos3 := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.hdr.ekAPk bEntry.spkPk
    let dkL ← fgPatchPure ddh maxLen pos1 pos2 pos3 pos4? ss st.sim.fgL
    let posRatchet := computeTwoSideOrPairPosPure P [] bEntry.spkSk msg.ephAPk bEntry.spkPk
    let rkOut ← fgRootPatchPure ddh maxLen dkL.1.rootKey posRatchet st.sim.fgRootL
    let stP : FgAuthM5RecvSimState S :=
      { st with sim := { st.sim with fgL := dkL.2, fgRootL := rkOut.2 } }
    let senderPrincipal? :=
      findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk
    let isUncorr : Bool := match senderPrincipal? with
      | some (_, sEntry) => !sEntry.corrupted
      | none             => false
    if isUncorr then
      return (.noneResp, stP)
    else
      let mkSeed := P.chainKdfSeed rkOut.1.2
      let ck1_1 := P.chainKdfNext rkOut.1.2
      match P.spqrInitRecv dkL.1.pqrKey msg.pqRatchetMsg with
      | none => return (.noneResp, stP)
      | some (_, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none => return (.noneResp, stP)
        | some pt =>
          let st' := { stP with sim := { stP.sim with base := updBase stP.sim.base } }
          match senderPrincipal? with
          | some _ => return (.recvHonestResp, st')
          | none   => return (.recvUnfreshResp dkL.1 rkOut.1.1 ck1_1 pt, st')

private def fgAuthM5RecvOPKPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if base.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, st)
  if !koskSenderOkTake S P base.principals st.sim.advKeyPows msg.hdr.ikAPk then
    return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let some (_, oEntry) := base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
    | return (.noneResp, st)
  if oEntry.consumed then return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
    return (.noneResp, st)
  let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, st)
  let pos4 := computeTwoSideOrPairPosPure P [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk
  let opks' := base.opkEntries.map (fun (idx, e) =>
    if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
  fgAuthM5RecvFinishPure S P ddh maxLen msg kEntry bEntry (some oEntry.opkPk) ss (some pos4)
    (fun b => { b with
      opkEntries := opks', usedRecvOPK := (k.val, j.val, o.val) :: b.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }) st

private def fgAuthM5RecvNoOPKPure (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) : ProbComp (AuthResponse × FgAuthM5RecvSimState S) := do
  let base := st.sim.base
  if !(msg.hdr.spkId == UInt32.ofNat j.val &&
       msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == none &&
       msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 &&
       msg.ephAPk.length == 32) then
    return (.noneResp, st)
  if base.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, st)
  if !koskSenderOkTake S P base.principals st.sim.advKeyPows msg.hdr.ikAPk then
    return (.noneResp, st)
  let some (_, kEntry) := base.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, st)
  let some (_, bEntry) := base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, st)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId
      msg.hdr.ekAPk
  if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
    return (.noneResp, st)
  let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, st)
  fgAuthM5RecvFinishPure S P ddh maxLen msg kEntry bEntry none ss none
    (fun b => { b with
      usedRecvNoOPK := (k.val, j.val, l.val) :: b.usedRecvNoOPK
      seenKyberBaseKeys := usedTriples' }) st

private def fgAuthM5RecvStepPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    ProbComp (AuthResponse × FgAuthM5RecvSimState S) :=
  match q with
  | .initPrin u => do
    let (resp, st1) ← fgAuthInitPrin1KeyPure P true uIdx U u ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .genSPK u j => do
    let (resp, st1) ← fgAuthGenSPK1KeyPure P uSk ddh true uIdx true uIdx bIdx S maxLen U V u j
      ⟨st.sim, st.sigBudget⟩
    return (resp, { st with sim := st1.sim, sigBudget := st1.sigBudget })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, st)
    else fgAuthM5RecvSendPure S P ddh maxLen (.sendOPK u i) u bundle m0 m1 st
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, st)
    else fgAuthM5RecvSendPure S P ddh maxLen (.sendNoOPK u i) u bundle m0 m1 st
  | .recvOPK k j o msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: st.sim.respRecs
      else st.sim.respRecs
    fgAuthM5RecvOPKPure S P ddh maxLen k j o msg
      { st with sim := { st.sim with respRecs := respRecs' } }
  | .recvNoOPK k j l msg =>
    let rRec : AuthRespRecord :=
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        rRec :: st.sim.respRecs
      else st.sim.respRecs
    fgAuthM5RecvNoOPKPure S P ddh maxLen k j l msg
      { st with sim := { st.sim with respRecs := respRecs' } }
  | q_other => do
    let (resp, sim') ← AuthDh3.fgAuthStepPure P ddh true uIdx bIdx S maxLen U V q_other st.sim
    return (resp, { st with sim := sim' })

private def fgAuthM5RecvStepHaltPure (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    ProbComp (AuthResponse × FgAuthM5RecvSimState S) :=
  if isTargetPrinCorrupted uIdx st.sim then
    pure (.noneResp, st)
  else
    fgAuthM5RecvStepPure P uSk ddh uIdx bIdx S maxLen U V q st

private def fgAuthM5RecvSimImpl (P : Primitives) (uSk : Bytes)
    (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) : QueryImpl (authSpec S) (StateT (FgAuthM5RecvSimState S) ProbComp) :=
  fun q => StateT.mk (fgAuthM5RecvStepHaltPure P uSk ddh uIdx bIdx S maxLen U V q)

private theorem simulateQ_gapDhFullImpl_embedPrim_findMPrim_matchIdeal {S : Setup}
    (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (ikB spkB : Bytes) (opk? : Option Bytes) (pqspkB : Bytes) (hdr : HandshakeHdr)
    (L : List (IdealAuthSession S)) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (FgGapDh.findMPrim
          (AuthSubHops1to3.matchIdealAuthHandshakePrim ikB spkB opk? pqspkB hdr) L)) =
      pure (L.find? (matchIdealAuthHandshake P ikB spkB opk? pqspkB hdr)) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim]
  induction L with
  | nil => rfl
  | cons s tl ih =>
    simp only [FgGapDh.findMPrim, simulateQ_bind,
      simulateQ_matchIdealAuthHandshakePrim_m5, pure_bind, List.find?_cons]
    cases matchIdealAuthHandshake P ikB spkB opk? pqspkB hdr s
    · exact ih
    · rfl

private theorem simulateQ_findHonestPrincipalPrim_take (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    simulateQ (primBaseImpl P) (SignalPqxdh.Security.findHonestPrincipalPrim S principals ikB) =
      pure (findHonestPrincipal P (principals.take S.N_dh) ikB) := by
  unfold SignalPqxdh.Security.findHonestPrincipalPrim findHonestPrincipal
  exact simulateQ_findMPrim P _ _ (fun _ => rfl) (principals.take S.N_dh)

private theorem simulateQ_gapDhFullImpl_embedPrim_checkBundleProvenanceExactPrim
    (S : Setup) (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (AuthSubHops1to3.checkBundleProvenanceExactPrim S principals spkBundles opkEntries bundle)) =
      pure (checkBundleProvenanceExact P (principals.take S.N_dh) spkBundles
        (opkEntries.take S.N_dh) bundle) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim]
  unfold AuthSubHops1to3.checkBundleProvenanceExactPrim checkBundleProvenanceExact
  rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim_take, pure_bind]
  cases findHonestPrincipal P (principals.take S.N_dh) bundle.ikB with
  | none => rfl
  | some kp =>
    rcases kp with ⟨k, _⟩; dsimp only
    cases bundle.opkB? with
    | none => simp
    | some op =>
      rcases op with ⟨_, opkPk⟩; dsimp only
      rw [simulateQ_bind, simulateQ_anyMPrim P _
        (fun ((u, _, _), e) => u == k && P.pow8 e.opkPk == P.pow8 opkPk) (fun _ => rfl),
        pure_bind]
      rfl

private theorem simulateQ_gapDhFullImpl_embedPrim_checkBundleSpkHonIdealPrim
    (S : Setup) (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) :
    simulateQ (gapDhFullImpl P ddh)
      (FgGapDh.embedPrim (spec := gapDhOracleSpec)
        (AuthSubHops1to3.checkBundleSpkHonIdealPrim S principals spkBundles bundle)) =
      pure (checkBundleSpkHonIdeal P (principals.take S.N_dh) (spkBundles.take S.N_dh) bundle) := by
  rw [FgGapDh.simulateQ_gapDhFullImpl_embedPrim]
  unfold AuthSubHops1to3.checkBundleSpkHonIdealPrim checkBundleSpkHonIdeal
  rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim_take, pure_bind]
  cases findHonestPrincipal P (principals.take S.N_dh) bundle.ikB with
  | none => rfl
  | some kp =>
    rcases kp with ⟨k, pEntry⟩; dsimp only
    apply simulateQ_anyMPrim
    rintro ⟨⟨u, _⟩, b⟩
    simp only [simulateQ_bind]; rfl

private theorem simulateQ_gapDhFullImpl_fgAuthM5RecvSendGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgAuthM5RecvSendGdh S maxLen sid u bundle m0 m1 st) =
      fgAuthM5RecvSendPure S P ddh maxLen sid u bundle m0 m1 st := by
  unfold fgAuthM5RecvSendGdh fgAuthM5RecvSendPure
  by_cases h1 : (m0.length != m1.length) = true
  · simp only [h1, ↓reduceIte, simulateQ_pure]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : st.sim.base.usedSendSessions.contains sid = true
  · simp only [h2, ↓reduceIte, simulateQ_pure]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  cases st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rfl
  | some pu =>
    rcases pu with ⟨_, uEntry⟩; dsimp only
    rw [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim, pure_bind]
    by_cases h3 : (!(match findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB with
        | some (_, pEntry) => !pEntry.corrupted | none => false) && (m0 != m1)) = true
    · simp only [h3, ↓reduceIte, simulateQ_pure]
    simp only [h3, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
      AuthDh3.simulateQ_gapDhFullImpl_embedPrim_koskBundleOkPrim, pure_bind]
    by_cases h4 : (!koskBundleOkTake S P st.sim.base.principals st.sim.base.spkBundles
        st.sim.base.opkEntries st.sim.advKeyPows bundle) = true
    · simp only [h4, ↓reduceIte, simulateQ_pure]
    simp only [h4, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
      simulateQ_gapDhFullImpl_unifGdh]
    refine bind_congr fun ekASk => ?_
    refine bind_congr fun kemCoins => ?_
    refine bind_congr fun ephASk => ?_
    refine bind_congr fun spqrCoins => ?_
    simp only [AuthDh3.simulateQ_gapDhFullImpl_embedPrim_resolveSigPkPrim,
      simulateQ_gapDhFullImpl_primGdhQ_sigVerify, pure_bind]
    by_cases h5 : (!(P.sigVerify (resolveSigPk P (st.sim.base.principals.take S.N_dh) bundle.ikB)
        (encodeEC bundle.spkB) bundle.spkSig &&
      P.sigVerify (resolveSigPk P (st.sim.base.principals.take S.N_dh) bundle.ikB)
        (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
    · simp only [h5, ↓reduceIte, simulateQ_pure]
    simp only [h5, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
      simulateQ_gapDhFullImpl_primGdhQ_kemEncaps, pure_bind]
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => rfl
    | some sc =>
      rcases sc with ⟨ss, kemCt⟩; dsimp only
      simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_x25519Base,
        simulateQ_gapDhFullImpl_embedPrim_checkBundleProvenanceExactPrim,
        simulateQ_gapDhFullImpl_embedPrim_checkBundleSpkHonIdealPrim, pure_bind]
      rcases hProv : checkBundleProvenanceExact P (st.sim.base.principals.take S.N_dh)
          st.sim.base.spkBundles (st.sim.base.opkEntries.take S.N_dh) bundle with
          ⟨spkHon, opkHon, pqspkHon⟩
      dsimp only
      by_cases hId : ((match findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB with
            | some (_, pEntry) => !pEntry.corrupted | none => false) ||
          ((findHonestPrincipal P (st.sim.base.principals.take S.N_dh) bundle.ikB).isSome &&
            checkBundleSpkHonIdeal P (st.sim.base.principals.take S.N_dh)
              (st.sim.base.spkBundles.take S.N_dh) bundle && pqspkHon)) = true
      · simp only [hId, ↓reduceIte, simulateQ_bind, simulateQ_gapDhFullImpl_unifGdh]
        refine bind_congr fun drKey => ?_
        refine bind_congr fun rk1 => ?_
        refine bind_congr fun ck1_0 => ?_
        refine bind_congr fun mkSeed => ?_
        refine bind_congr fun ck1_1 => ?_
        simp only [AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitSend, pure_bind]
        cases P.spqrInitSend drKey.pqrKey spqrCoins with
        | none => rfl
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          rw [simulateQ_bind, simulateQ_gapDhFullImpl_unifGdh]; refine bind_congr fun mk => ?_
          rw [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_aeadEnc, pure_bind]
          split_ifs <;> rfl
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
          AuthDh3.simulateQ_gapDhFullImpl_embedPrim_lookupSpkSkPrim,
          simulateQ_gapDhFullImpl_computeTwoSideOrPairPos, simulateQ_gapDhFullImpl_computeOptPos,
          simulateQ_gapDhFullImpl_fgPatch, pure_bind]
        refine bind_congr fun dkL => ?_
        simp only [simulateQ_gapDhFullImpl_primGdhQ_x25519,
          simulateQ_gapDhFullImpl_mkSecretPos, simulateQ_gapDhFullImpl_fgRootPatch, pure_bind]
        refine bind_congr fun rkOut => ?_
        simp only [AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfSeed,
          AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfNext,
          AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitSend, pure_bind]
        cases P.spqrInitSend dkL.1.pqrKey spqrCoins with
        | none => rfl
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          simp only [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_deriveMsgKeys,
            AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_aeadEnc, pure_bind]
          split_ifs <;> rfl

private theorem simulateQ_gapDhFullImpl_fgAuthM5RecvFinishGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (msg : PreKeyMsg) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (ss : Bytes) (pos4? : Option FgPoS)
    (updBase : AuthState S → AuthState S) (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh)
      (fgAuthM5RecvFinishGdh S maxLen msg kEntry bEntry opkPk? ss pos4? updBase st) =
      fgAuthM5RecvFinishPure S P ddh maxLen msg kEntry bEntry opkPk? ss pos4? updBase st := by
  unfold fgAuthM5RecvFinishGdh fgAuthM5RecvFinishPure
  rw [simulateQ_bind, simulateQ_gapDhFullImpl_embedPrim_findMPrim_matchIdeal, pure_bind]
  cases (st.idealSessions.take S.N_send_tot).find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_pow8, pure_bind]
    by_cases hE : (P.pow8 msg.ephAPk != P.pow8 s.ephAPk) = true
    · simp [hE]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitRecv, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => rfl
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        by_cases hM : (sameSaltKey spqrSalt? s.spqrSalt? &&
            firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
            msg.aeadCt == s.aeadCt) = true
        · simp only [hM, ↓reduceIte, simulateQ_bind,
            AuthDh3.simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim, pure_bind]
          cases findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk <;> rfl
        · simp [hM]
  | none =>
    simp only [simulateQ_bind, simulateQ_gapDhFullImpl_computeTwoSideOrPairPos,
      simulateQ_gapDhFullImpl_fgPatch, pure_bind]
    refine bind_congr fun dkL => ?_
    simp only [simulateQ_gapDhFullImpl_fgRootPatch]
    refine bind_congr fun rkOut => ?_
    simp only [AuthDh3.simulateQ_gapDhFullImpl_embedPrim_findHonestPrincipalPrim,
      pure_bind]
    by_cases hU : (match findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk with
        | some (_, sEntry) => !sEntry.corrupted | none => false) = true
    · simp [hU]
    · simp only [hU, Bool.false_eq_true, ↓reduceIte]
      unfold fgAuthM5RecvFinishNonIdealGdh
      simp only [simulateQ_bind,
        AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfSeed,
        AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_chainKdfNext,
        AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_spqrInitRecv, pure_bind]
      cases P.spqrInitRecv dkL.1.pqrKey msg.pqRatchetMsg with
      | none => rfl
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        simp only [simulateQ_bind, AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_deriveMsgKeys,
          AuthDh3.simulateQ_gapDhFullImpl_primGdhQ_aeadDec, pure_bind]
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkOut.1.2) spqrSalt?)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none => rfl
        | some pt =>
          cases findHonestPrincipal P (st.sim.base.principals.take S.N_dh) msg.hdr.ikAPk <;> rfl

private theorem simulateQ_gapDhFullImpl_fgAuthM5RecvOPKGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgAuthM5RecvOPKGdh S maxLen k j o msg st) =
      fgAuthM5RecvOPKPure S P ddh maxLen k j o msg st := by
  unfold fgAuthM5RecvOPKGdh fgAuthM5RecvOPKPure
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte, simulateQ_pure]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : st.sim.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
  · simp only [h2, ↓reduceIte, simulateQ_pure]
  simp only [h2, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
    AuthDh3.simulateQ_gapDhFullImpl_embedPrim_koskSenderOkPrim, pure_bind]
  by_cases h3 : (!koskSenderOkTake S P st.sim.base.principals st.sim.advKeyPows msg.hdr.ikAPk) = true
  · simp only [h3, ↓reduceIte, simulateQ_pure]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some pk =>
    rcases pk with ⟨_, kEntry⟩
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some pb =>
      rcases pb with ⟨_, bEntry⟩
      cases st.sim.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rfl
      | some po =>
        rcases po with ⟨_, oEntry⟩; dsimp only
        by_cases h4 : oEntry.consumed = true
        · simp only [h4, ↓reduceIte, simulateQ_pure]
        simp only [h4, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
          simulateQ_gapDhFullImpl_primGdhQ_isCanonical, pure_bind]
        by_cases h5 : (!(checkAndMarkKyberBaseKeySeen st.sim.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · simp only [h5, ↓reduceIte, simulateQ_pure]
        simp only [h5, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
          simulateQ_gapDhFullImpl_primGdhQ_kemDecaps, pure_bind]
        cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => rfl
        | some ss =>
          rw [simulateQ_bind, simulateQ_gapDhFullImpl_computeTwoSideOrPairPos, pure_bind]
          exact simulateQ_gapDhFullImpl_fgAuthM5RecvFinishGdh S P ddh maxLen msg kEntry bEntry
            (some oEntry.opkPk) ss _ _ st

private theorem simulateQ_gapDhFullImpl_fgAuthM5RecvNoOPKGdh (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgAuthM5RecvNoOPKGdh S maxLen k j l msg st) =
      fgAuthM5RecvNoOPKPure S P ddh maxLen k j l msg st := by
  unfold fgAuthM5RecvNoOPKGdh fgAuthM5RecvNoOPKPure
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp only [h1, ↓reduceIte, simulateQ_pure]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : st.sim.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
  · simp only [h2, ↓reduceIte, simulateQ_pure]
  simp only [h2, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
    AuthDh3.simulateQ_gapDhFullImpl_embedPrim_koskSenderOkPrim, pure_bind]
  by_cases h3 : (!koskSenderOkTake S P st.sim.base.principals st.sim.advKeyPows msg.hdr.ikAPk) = true
  · simp only [h3, ↓reduceIte, simulateQ_pure]
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  cases st.sim.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rfl
  | some pk =>
    rcases pk with ⟨_, kEntry⟩
    cases st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rfl
    | some pb =>
      rcases pb with ⟨_, bEntry⟩; dsimp only
      simp only [simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_isCanonical, pure_bind]
      by_cases h5 : (!(checkAndMarkKyberBaseKeySeen st.sim.base.seenKyberBaseKeys k.val
          msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
          !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
      · simp only [h5, ↓reduceIte, simulateQ_pure]
      simp only [h5, Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_gapDhFullImpl_primGdhQ_kemDecaps, pure_bind]
      cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
      | none => rfl
      | some ss =>
        exact simulateQ_gapDhFullImpl_fgAuthM5RecvFinishGdh S P ddh maxLen msg kEntry bEntry
          none ss none _ st

private theorem simulateQ_gapDhWithSignFullImpl_fgAuthM5RecvStepHalt
    (P : Primitives) (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool)
    (uIdx bIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : AuthQuery S) (st : FgAuthM5RecvSimState S) :
    simulateQ (gapDhWithSignFullImpl P uSk ddh)
      (fgAuthM5RecvStepHalt uIdx bIdx S maxLen U V q st) =
      fgAuthM5RecvStepHaltPure P uSk ddh uIdx bIdx S maxLen U V q st := by
  unfold fgAuthM5RecvStepHalt fgAuthM5RecvStepHaltPure
  split_ifs
  · simp
  · cases q with
    | initPrin u =>
      simp only [fgAuthM5RecvStep, fgAuthM5RecvStepPure, simulateQ_bind,
        simulateQ_gapDhWithSignFullImpl_fgAuthInitPrin1KeyGdh, simulateQ_pure]
    | genSPK u j =>
      simp only [fgAuthM5RecvStep, fgAuthM5RecvStepPure, simulateQ_bind,
        simulateQ_gapDhWithSignFullImpl_fgAuthGenSPK1KeyGdh, simulateQ_pure]
    | sendOPK u i bundle m0 m1 =>
      unfold fgAuthM5RecvStep fgAuthM5RecvStepPure
      by_cases hO : bundle.opkB?.isNone = true
      · simp only [hO, ↓reduceIte, simulateQ_pure]
      · simp only [hO, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign]
        exact simulateQ_gapDhFullImpl_fgAuthM5RecvSendGdh S P ddh maxLen (.sendOPK u i) u bundle
          m0 m1 st
    | sendNoOPK u i bundle m0 m1 =>
      unfold fgAuthM5RecvStep fgAuthM5RecvStepPure
      by_cases hO : bundle.opkB?.isSome = true
      · simp only [hO, ↓reduceIte, simulateQ_pure]
      · simp only [hO, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign]
        exact simulateQ_gapDhFullImpl_fgAuthM5RecvSendGdh S P ddh maxLen (.sendNoOPK u i) u bundle
          m0 m1 st
    | recvOPK k j o msg =>
      unfold fgAuthM5RecvStep fgAuthM5RecvStepPure
      rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign]
      exact simulateQ_gapDhFullImpl_fgAuthM5RecvOPKGdh S P ddh maxLen k j o msg _
    | recvNoOPK k j l msg =>
      unfold fgAuthM5RecvStep fgAuthM5RecvStepPure
      rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign]
      exact simulateQ_gapDhFullImpl_fgAuthM5RecvNoOPKGdh S P ddh maxLen k j l msg _
    | corruptIK _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _ | revealDhSecrets | registerKey _ =>
      simp only [fgAuthM5RecvStep, fgAuthM5RecvStepPure, simulateQ_bind,
        simulateQ_gapDhWithSignFullImpl_liftGdhToSign, AuthDh3.simulateQ_gapDhFullImpl_fgAuthStep,
        simulateQ_pure]

private theorem gapDhWithSignExp_fgAuth1KeyGapDhRecvAdvAt_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (uIdx bIdx : ℕ) (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhRecvAdvAt uIdx bIdx S b A) =
    (do
      let u ← sampleScalar32
      let v ← sampleScalar32
      let U := P.x25519Base u
      let V := P.x25519Base v
      let secb ← $ᵗ Bool
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (FgAuthM5RecvSimState S) ProbComp) +
        fgAuthM5RecvSimImpl P u ddh uIdx bIdx S b.q_total U V
      let (_, finalSt) ← (simulateQ impl A.1.run).run (FgAuthM5RecvSimState.empty S secb)
      return (pow8 (pureExtractCdhFromAuthM5Recv S P ddh b.q_total U V finalSt) ==
        pow8 (P.x25519 u V))) := by
  unfold gapDhWithSignExp fgAuth1KeyGapDhRecvAdvAt
  congr 1; funext u; congr 1; funext v
  change (simulateQ (gapDhWithSignFullImpl P u ddh)
      (fgAuthM5RecvGapDhRunAt uIdx bIdx S b A (P.x25519Base u) (P.x25519Base v)) >>=
    fun Z => pure (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) = _
  unfold fgAuthM5RecvGapDhRunAt
  rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  congr 1; funext secb
  rw [simulateQ_bind,
    simulateQ_gapDhWithSignFullImpl_runWithGdhSignStep P u ddh _ _
      (simulateQ_gapDhWithSignFullImpl_fgAuthM5RecvStepHalt P u ddh uIdx bIdx S b.q_total
        (P.x25519Base u) (P.x25519Base v)),
    bind_assoc]
  congr 1; funext ⟨_, finalSt⟩
  rw [simulateQ_gapDhWithSignFullImpl_liftGdhToSign,
    simulateQ_gapDhFullImpl_extractCdhFromAuthM5Recv, pure_bind]

/-! ## Direct one-key step coupling for `fgAuth1KeyGapDhRecvAdvAt` -/

private def deadAuthM5Dh1 {S : Setup} (uIdx : ℕ) (tr : AuthM5G4TraceState S) : Bool :=
  match tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
  | some (_, uEntry) => uEntry.corrupted
  | none             => false

private def deadAndUnlatchedM5Dh1 {S : Setup} (uIdx bIdx : ℕ) (tr : AuthM5G4TraceState S) : Bool :=
  deadAuthM5Dh1 uIdx tr && !tr.latchedDh1.contains (uIdx, bIdx)

private theorem badAuthM5Dh1LatchedAt_eq_false_of_dead {S : Setup} (P : Primitives)
    (maxLen uIdx bIdx : ℕ) (tr : AuthM5G4TraceState S)
    (hD : deadAndUnlatchedM5Dh1 uIdx bIdx tr = true) :
    badAuthM5Dh1LatchedAt P maxLen uIdx bIdx tr = false := by
  unfold deadAndUnlatchedM5Dh1 at hD
  rcases Bool.and_eq_true_iff.mp hD with ⟨hDead, hNotL⟩
  have hLF : tr.latchedDh1.contains (uIdx, bIdx) = false := by simpa using hNotL
  unfold badAuthM5Dh1LatchedAt; rw [hLF, Bool.false_or]
  unfold deadAuthM5Dh1 at hDead; unfold badAuthM5Dh1At
  cases hF : tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hF] at hDead
  | some up =>
    rw [hF] at hDead; rcases up with ⟨_, uEntry⟩; dsimp only at hDead ⊢
    cases tr.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rfl
    | some bp => rcases bp with ⟨_, bEntry⟩; simp [hDead]

private theorem evalDist_simulateQ_fgAuthM5RecvSimImpl_halted {S : Setup} (P : Primitives)
    (uSk : Bytes) (ddh : Bytes → Bytes → Bytes → Bool) (uIdx bIdx maxLen : ℕ) (U V : Bytes)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (obs : FgAuthM5RecvSimState S → ProbComp Bool)
    (st : FgAuthM5RecvSimState S) (hCorr : isTargetPrinCorrupted uIdx st.sim = true) :
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (FgAuthM5RecvSimState S) ProbComp) +
      fgAuthM5RecvSimImpl P uSk ddh uIdx bIdx S maxLen U V
    𝒟[(simulateQ full2 oa).run st >>= fun x => obs x.2] {true} = 𝒟[obs st] {true} := by
  intro full2; induction oa using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · dsimp only [full2]; rw [simulateQ_run_query_inl, bind_assoc]
      exact evalDist_bind_true_eq_const_of_support _ _ (𝒟[obs st] {true}) (fun u _ => ih u)
    · dsimp only [full2]
      have hHalt : (fgAuthM5RecvSimImpl P uSk ddh uIdx bIdx S maxLen U V gq).run st =
          pure (.noneResp, st) := by
        unfold fgAuthM5RecvSimImpl fgAuthM5RecvStepHaltPure; simp [hCorr]
      rw [simulateQ_run_query_inr, hHalt, pure_bind]; exact ih .noneResp

private theorem evalDist_bind_true_le_of_support_const {α : Type}
    (m : ProbComp α) (k1 : α → ProbComp Bool) (m2 : ProbComp Bool)
    (h : ∀ x ∈ support m, 𝒟[k1 x] {true} ≤ 𝒟[m2] {true}) :
    𝒟[m >>= k1] {true} ≤ 𝒟[m2] {true} := by
  rw [← evalDist_bind_true_eq_const_of_support m (fun _ => m2) (𝒟[m2] {true}) (fun _ _ => rfl)]
  exact evalDist_bind_true_mono_of_support m k1 (fun _ => m2) h

/-- 3-budget induction for step coupling with reference dead-state and simulator halt-state. -/
private theorem evalDist_simulateQ_le_of_step_or_dead_or_halt_3
    {S : Setup} {St1 St2 α : Type}
    (dead : St1 → Bool) (halt : St2 → Bool)
    (Inv : ℕ → ℕ → ℕ → St1 → St2 → Prop)
    (impl1 : QueryImpl (authSpec S) (StateT St1 ProbComp))
    (impl2 : QueryImpl (authSpec S) (StateT St2 ProbComp))
    (obs1 : α × St1 → ProbComp Bool) (obs2 : St2 → ProbComp Bool)
    (hDeadPres : ∀ q s1, dead s1 = true → ∀ x ∈ support ((impl1 q).run s1), dead x.2 = true)
    (hHaltSim : ∀ {β : Type} (oa : OracleComp (unifSpec + authSpec S) β) (s2 : St2),
      halt s2 = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2)
        oa).run s2 >>= fun x => obs2 x.2] {true} = 𝒟[obs2 s2] {true})
    (hStep : ∀ q remT remS remR s1 s2,
      dead s1 = false → Inv (remT + 1) remS remR s1 s2 →
      (isAuthSendQuery (.inr q) → 0 < remS) →
      (isAuthRecvQuery (.inr q) → 0 < remR) →
      ∀ (k1 : AuthResponse × St1 → ProbComp Bool) (k2 : AuthResponse × St2 → ProbComp Bool),
      (∀ r s1' s2', dead s1' = false →
        Inv remT (remS - if isAuthSendQuery (.inr q) then 1 else 0)
          (remR - if isAuthRecvQuery (.inr q) then 1 else 0) s1' s2' →
        𝒟[k1 (r, s1')] {true} ≤ 𝒟[k2 (r, s2')] {true}) →
      (∀ r s1', dead s1' = true → 𝒟[k1 (r, s1')] {true} = 0) →
      (∀ r s2', halt s2' = true → 𝒟[k2 (r, s2')] {true} = 𝒟[obs2 s2'] {true}) →
      𝒟[(impl1 q).run s1 >>= k1] {true} ≤ 𝒟[(impl2 q).run s2 >>= k2] {true})
    (hDeadZero : ∀ a s1, dead s1 = true → 𝒟[obs1 (a, s1)] {true} = 0)
    (hTerm : ∀ a remT remS remR s1 s2, dead s1 = false → Inv remT remS remR s1 s2 →
      𝒟[obs1 (a, s1)] {true} ≤ 𝒟[obs2 s2] {true})
    (oa : OracleComp (unifSpec + authSpec S) α) :
    ∀ remT remS remR,
      IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      IsQueryBoundP oa isAuthSendQuery remS →
      IsQueryBoundP oa isAuthRecvQuery remR →
      ∀ s1 s2, Inv remT remS remR s1 s2 →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1)
        oa).run s1 >>= obs1] {true} ≤
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2)
        oa).run s2 >>= fun x => obs2 x.2] {true} := by
  have hDeadZeroRun : ∀ (c : OracleComp (unifSpec + authSpec S) α) (s1 : St1),
      dead s1 = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1)
        c).run s1 >>= obs1] {true} = 0 := by
    intro c; induction c using OracleComp.inductionOn with
    | pure a => intro s1 hD; simpa [simulateQ_pure] using hDeadZero a s1 hD
    | query_bind q mx ih =>
      intro s1 hD; rcases q with uq | gq
      · rw [simulateQ_run_query_inl, bind_assoc]
        exact evalDist_bind_true_eq_const_of_support _ _ 0 (fun u _ => ih u s1 hD)
      · rw [simulateQ_run_query_inr, bind_assoc]
        exact evalDist_bind_true_eq_const_of_support _ _ 0 (fun x hx => ih x.1 x.2 (hDeadPres gq s1 hD x hx))
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remS remR _ _ _ s1 s2 hInv
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    cases hD : dead s1
    · exact hTerm a remT remS remR s1 s2 hD hInv
    · rw [hDeadZero a s1 hD]; exact bot_le
  | query_bind q mx ih =>
    intro remT remS remR hT hS hR s1 s2 hInv
    rw [isQueryBoundP_query_bind_iff] at hT hS hR
    rcases q with uq | gq
    · rcases hT with ⟨_, hT'⟩; rcases hS with ⟨_, hS'⟩; rcases hR with ⟨_, hR'⟩
      simp only [isGameQuery, isAuthSendQuery, isAuthRecvQuery, Bool.false_eq_true, ↓reduceIte] at hT' hS' hR'
      rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
      exact evalDist_bind_true_mono_of_support _ _ _ (fun u _ => ih u remT remS remR (hT' u) (hS' u) (hR' u) s1 s2 hInv)
    · rcases hT with ⟨hT0, hT'⟩; rcases hS with ⟨hS0, hS'⟩; rcases hR with ⟨hR0, hR'⟩
      have hTPos : 0 < remT := hT0.elim (fun h => False.elim (h rfl)) id
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hTPos)
      have hT'' : ∀ r, IsQueryBoundP (mx r) (fun q => isGameQuery q = true) remT' := fun r => by
        have hr := hT' r
        have hEq : isGameQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) = true := rfl
        simp only [hEq, ↓reduceIte] at hr
        exact hr
      have hSubS : (if isAuthSendQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) then remS - 1 else remS) =
          remS - if isAuthSendQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) then 1 else 0 := by
        split_ifs <;> simp
      have hSubR : (if isAuthRecvQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) then remR - 1 else remR) =
          remR - if isAuthRecvQuery (Sum.inr gq : ℕ ⊕ AuthQuery S) then 1 else 0 := by
        split_ifs <;> simp
      cases hD : dead s1
      · rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc]
        refine hStep gq remT' remS remR s1 s2 hD hInv
          (fun hs => hS0.elim (fun h => False.elim (h hs)) id)
          (fun hr => hR0.elim (fun h => False.elim (h hr)) id) _ _
          (fun r s1' s2' _ hInv' => ih r remT' _ _ (hT'' r) (hS' r) (hR' r) s1' s2'
            (by rw [hSubS, hSubR]; exact hInv'))
          (fun r s1' hD' => hDeadZeroRun (mx r) s1' hD')
          (fun r s2' hH' => hHaltSim (mx r) s2' hH')
      · rw [hDeadZeroRun (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) s1 hD]
        exact bot_le

/-- Direct one-key simulation invariant between pre-sampled traced `.g4_fn` state `tr` and
`FgAuthM5RecvSimState S` `st`, pairing `st.sim` with a `clearAuthSecSign uIdx`-related erased
state `stGhost` so all existing `FgGapDh` coupling lemmas apply verbatim. -/
private def FgAuthM5RecvSimInv (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (remT remS remR : ℕ) (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S) : Prop :=
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  let base := tr.mst.hyb.base
  ∃ stGhost : FgAuthSimState S,
    st.sim = clearAuthSecSign uIdx stGhost ∧
    FgAuthBaseRel true uIdx bIdx stGhost.base base ∧
    st.idealSessions = tr.mst.hyb.idealSessions ∧
    st.sendRecs = tr.sendRecs ∧
    stGhost.respRecs = tr.respRecs ∧
    FgAdvEq P stGhost.advRoLog tr.advRoLog stGhost.advKeyPows base.advKeys ∧
    FgCacheRel R b.q_total stGhost.fgL stGhost.rawRoCache base.roCache ∧
    FgRootCacheRel P vSk b.q_total stGhost.fgRootL base.rootRoCache ∧
    stGhost.fgL.length + remT ≤ b.q_total ∧
    stGhost.fgRootL.length + remT ≤ b.q_total ∧
    tr.advRoLog.length + remT ≤ b.q_total ∧
    base.advKeys.length + remT ≤ b.q_total ∧
    tr.sendRecs.length + remS ≤ S.N_send_tot ∧
    tr.mst.hyb.idealSessions.length + remS ≤ S.N_send_tot ∧
    tr.respRecs.length + remR ≤ S.N_recv_tot ∧
    ValidAuthEcFg S P base ∧
    (∀ kv ∈ base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
      kv.2.secIKAsign = kv.2.secIKA0 ∧ ((kv.1 == uIdx) = true → kv.2.secIKA0 = uSk)) ∧
    (∀ kv ∈ base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)) ∧
    (∀ kv ∈ base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
    (∀ s ∈ base.sessions, s.ekASk.length = 32 ∧ s.ephASk.length = 32) ∧
    2 * min S.N_spk_tot S.N_recv ≤
      (bundleSignedMessages uIdx base.spkBundles).length + 2 * st.sigBudget ∧
    tr.latchedDh1.contains (uIdx, bIdx) = false

private theorem fgAuthM5RecvSimInv_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk b.q_total S.N_send_tot S.N_recv_tot
      (AuthM5G4TraceState.empty S secb) (FgAuthM5RecvSimState.empty S secb) := by
  refine ⟨FgAuthSimState.empty S secb, rfl, fgAuthBaseRel_empty S true uIdx bIdx secb, rfl, rfl,
    rfl, ⟨rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩,
    ⟨by simp [FgAuthSimState.empty], rfl, List.Forall₂.nil⟩,
    ⟨by simp [FgAuthSimState.empty], List.Forall₂.nil⟩,
    by simp [FgAuthSimState.empty], by simp [FgAuthSimState.empty],
    by simp [AuthM5G4TraceState.empty], by simp [AuthM5G4TraceState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty],
    by simp [AuthM5G4TraceState.empty], by simp [AuthM5G4TraceState.empty, AuthM5State.empty, AuthHybridState.empty],
    by simp [AuthM5G4TraceState.empty],
    validAuthEcFg_empty S P secb,
    fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h),
    by simp [AuthM5G4TraceState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty,
      FgAuthM5RecvSimState.empty, bundleSignedMessages],
    rfl⟩

private theorem initSendRecDh1Cand_clearTargetPrinSecSign {S : Setup} (P : Primitives) (tIdx : ℕ)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (advKeyPows : List (Bytes × Bytes)) :
    initSendRecDh1Cand S P
        (principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)))
        spkBundles advKeyPows =
      initSendRecDh1Cand S P principals spkBundles advKeyPows := by
  funext rec; unfold initSendRecDh1Cand lookupSenderIkPk
  rw [find?_idx_map_clearTargetPrinSecSign]
  cases principals.find? (fun (idx, _) => idx == rec.1) with
  | none => rfl
  | some p => rcases p with ⟨idx, e⟩; simp [clearTargetPrinSecSign_ikAPk]

private theorem lookupSenderIkPk_erasePrincipalsFg_m5 (uIdx sIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) :
    lookupSenderIkPk (erasePrincipalsFg uIdx principals) sIdx = lookupSenderIkPk principals sIdx := by
  unfold lookupSenderIkPk
  rw [find?_idx_erasePrincipalsFg]
  cases principals.find? (fun (idx, _) => idx == sIdx) with
  | none => rfl
  | some p => rcases p with ⟨_, e⟩; exact erasePrincipalEntryFg_ikAPk _ _ _

private theorem pureExtractCdhFromAuthM5Recv_wins_of_bad {S : Setup} (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (remT remS remR : ℕ) (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR tr st)
    (hBad : badAuthM5Dh1At P b.q_total uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs
      tr.respRecs = true) :
    (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
      (P.x25519Base uSk) (P.x25519Base vSk) st) == P.pow8 (P.x25519 uSk (P.x25519Base vSk))) =
      true := by
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, _, hSendEq, hRespEq, hAdvEq, _, _, _, _,
    hAdvRoLen, hAdvKeysLen, _, _, _, _, hPrins, hSpks, _, _, _, _⟩
  unfold badAuthM5Dh1At at hBad
  cases hFP : tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hFP] at hBad; cases hBad
  | some up =>
    rcases up with ⟨u0, uEntry⟩; rw [hFP] at hBad
    cases hFB : tr.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hFB] at hBad; cases hBad
    | some bp =>
      rcases bp with ⟨k0, bEntry⟩; rw [hFB] at hBad; dsimp only at hBad
      rcases Bool.and_eq_true_iff.mp hBad with ⟨_, hAny⟩
      have huMem := List.mem_of_find?_eq_some hFP
      have huIdx : (u0 == uIdx) = true :=
        List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hFP
      have hbMem := List.mem_of_find?_eq_some hFB
      have hbIdx : (spkBundleFlatIdxVal S k0 == bIdx) = true :=
        List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
          spkBundleFlatIdxVal S x.1 == bIdx) hFB
      have huEq : uEntry.secIKA0 = uSk := (hPrins (u0, uEntry) huMem).2.2.2 huIdx
      have huPkEq : uEntry.ikAPk = P.x25519Base uSk := by
        rw [(hPrins (u0, uEntry) huMem).2.1, huEq]
      have hbSkEq : bEntry.spkSk = vSk := (hSpks (k0, bEntry) hbMem).2.2 hbIdx
      have hbPkEq : bEntry.spkPk = P.x25519Base vSk := by
        rw [(hSpks (k0, bEntry) hbMem).2.1, hbSkEq]
      rw [huEq, huPkEq, hbPkEq] at hAny
      have hAdvPowsEq : st.sim.advKeyPows =
          tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)) := by
        rw [hSimEq, clearAuthSecSign_advKeyPows, hAdvEq.2.1]
      unfold pureExtractCdhFromAuthM5Recv; dsimp only
      cases hFindAdv : (st.sim.advKeyPows.take b.q_total).find?
          (fun (_, wPk) => wPk == P.pow8 (P.x25519Base uSk)) with
      | some kp =>
        rcases kp with ⟨sk, wPk⟩; dsimp only
        have hMemTake := List.mem_of_find?_eq_some hFindAdv
        have hMemAdv : (sk, wPk) ∈ st.sim.advKeyPows := List.mem_of_mem_take hMemTake
        have hWPkEq : wPk = P.pow8 (P.x25519Base uSk) :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Bytes × Bytes) =>
            x.2 == P.pow8 (P.x25519Base uSk)) hFindAdv)
        rw [hAdvPowsEq] at hMemAdv
        rcases List.mem_map.mp hMemAdv with ⟨⟨sk', pk'⟩, hMemRaw, hPairEq⟩
        injection hPairEq with hSkEq hW'Eq
        subst hSkEq
        rcases hAdvEq.2.2 (sk', pk') hMemRaw with ⟨hSkLen, hPkEq⟩
        have hPowEq : P.pow8 (P.x25519Base sk') = P.pow8 (P.x25519Base uSk) := by
          rw [← hPkEq, hW'Eq, hWPkEq]
        have hDhEq : P.x25519 sk' (P.x25519Base vSk) = P.x25519 uSk (P.x25519Base vSk) := by
          rw [hP.toWellFormedPrimitivesδ.x25519_comm sk' vSk,
            hP.toWellFormedPrimitivesδ.x25519_pow8_congr vSk (P.x25519Base sk') (P.x25519Base uSk)
              (hP.toWellFormedPrimitivesδ.x25519Base_len sk')
              (hP.toWellFormedPrimitivesδ.x25519Base_len uSk) hPowEq,
            hP.toWellFormedPrimitivesδ.x25519_comm vSk uSk]
        rw [hDhEq]; simp
      | none =>
        have hNotAdv : (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
            |>.take b.q_total).any (fun (_, powPk) => powPk == P.pow8 (P.x25519Base uSk)) = false := by
          rw [← hAdvPowsEq]
          cases hA : (st.sim.advKeyPows.take b.q_total).any
              (fun (_, wPk) => wPk == P.pow8 (P.x25519Base uSk))
          · rfl
          · rcases List.any_eq_true.mp hA with ⟨p, hp, hEq⟩
            have hSome := List.find?_eq_none.mp hFindAdv p hp
            exact False.elim (hSome hEq)
        rw [hNotAdv, Bool.false_or] at hAny
        have hMemDisj :
            P.x25519 uSk (P.x25519Base vSk) ∈ (st.sim.advRoLog.take b.q_total).map extractDh1 ∨
            P.x25519 uSk (P.x25519Base vSk) ∈ (st.sendRecs.take S.N_dh).map
              (initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles
                st.sim.advKeyPows) ∨
            P.x25519 uSk (P.x25519Base vSk) ∈ (st.sim.respRecs.take S.N_sess_tot).map
              (respAuthDh1Cand S P st.sim.base.spkBundles) := by
          rcases Bool.or_eq_true_iff.mp hAny with h12 | h3
          · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
            · rcases List.any_eq_true.mp h1 with ⟨sec, hSec, hEq⟩
              refine Or.inl ?_
              rw [hSimEq, clearAuthSecSign_advRoLog, hAdvEq.1,
                List.take_of_length_le (by omega), ← beq_iff_eq.mp hEq]
              exact List.mem_map_of_mem (List.mem_of_mem_take hSec)
            · rcases List.any_eq_true.mp h2 with ⟨rec, hRec, hEq⟩
              refine Or.inr (Or.inl ?_)
              rw [hSendEq, hSimEq, clearAuthSecSign_base_principals, clearAuthSecSign_base_spkBundles,
                clearAuthSecSign_advKeyPows, initSendRecDh1Cand_clearTargetPrinSecSign,
                hBaseRel.principals_eq, hBaseRel.spkBundles_eq, hAdvEq.2.1]
              have hCandEq : initSendRecDh1Cand S P (erasePrincipalsFg uIdx tr.mst.hyb.base.principals)
                  (eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles)
                  (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec =
                  P.x25519 uSk (P.x25519Base vSk) := by
                rw [← beq_iff_eq.mp hEq]; unfold initSendRecDh1Cand
                rw [lookupSenderIkPk_erasePrincipalsFg_m5]
              rw [← hCandEq]; exact List.mem_map_of_mem hRec
          · rcases List.any_eq_true.mp h3 with ⟨r, hr, hEq⟩
            refine Or.inr (Or.inr ?_)
            rw [hSimEq, clearAuthSecSign_respRecs, clearAuthSecSign_base_spkBundles,
              hRespEq, hBaseRel.spkBundles_eq, ← beq_iff_eq.mp hEq]
            exact List.mem_map_of_mem hr
        exact AuthDh3.find?_ddh_3way_wins_of_mem P hP.toWellFormedPrimitivesδ uSk vSk _ _ _ hMemDisj

private theorem fgAuthM5RecvSimInv_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (remT remS remR : ℕ) (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR tr st) :
    𝒟[(pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx tr) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true} := by
  have hLatch : tr.latchedDh1.contains (uIdx, bIdx) = false := by
    rcases hInv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hL⟩
    exact hL
  unfold badAuthM5Dh1LatchedAt; rw [hLatch, Bool.false_or]
  cases hBad : badAuthM5Dh1At P b.q_total uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs
      tr.respRecs
  · simp
  · rw [pureExtractCdhFromAuthM5Recv_wins_of_bad b P hP uIdx bIdx uSk vSk huSk hvSk
      remT remS remR tr st hInv hBad]

private theorem find?_map_corrupt (ps : List (Nat × PrincipalEntry)) (uVal target : ℕ) :
    (ps.map (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e))).find?
      (fun (idx, _) => idx == target) =
    (ps.find? (fun (idx, _) => idx == target)).map
      (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)) := by
  have hP : (fun (x : Nat × PrincipalEntry) => x.1 == target) ∘
      (fun ((idx, e) : Nat × PrincipalEntry) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)) =
      (fun (x : Nat × PrincipalEntry) => x.1 == target) := by
    funext ⟨idx, e⟩; dsimp; split_ifs <;> rfl
  rw [List.find?_map, hP]

private theorem authM5G4TraceSendStep_preserves_latched {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (tr : AuthM5G4TraceState S) (x : AuthResponse × AuthM5G4TraceState S)
    (hx : x ∈ support (authM5G4TraceSendStep S P sid u bundle m0 m1 tr)) :
    x.2.latchedDh1 = tr.latchedDh1 := by
  have hIf : ∀ {α : Type} (c : Bool) (m1 m2 : ProbComp α) (y : α),
      y ∈ support (if c then m1 else m2) → (c = true ∧ y ∈ support m1) ∨ (c = false ∧ y ∈ support m2) := by
    intro _ c _ _ _ hy; cases c with | true => exact Or.inl ⟨rfl, hy⟩ | false => exact Or.inr ⟨rfl, hy⟩
  unfold authM5G4TraceSendStep at hx
  rcases hIf _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
  · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
  rcases hIf _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
  · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
  cases hU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hU] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
  | some _ =>
    rw [hU] at hx; dsimp only at hx
    rcases hIf _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
    · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
    rcases hIf _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
    · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
    simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, _, _, _, _, hx⟩
    rcases hIf _ _ _ _ hx with ⟨_, h1⟩ | ⟨_, hx⟩
    · simp only [support_pure, Set.mem_singleton_iff] at h1; subst h1; rfl
    cases hK : P.kemEncaps bundle.pqspkB _ with
    | none => rw [hK] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some _ =>
      rw [hK] at hx; dsimp only at hx
      rcases hPr : checkBundleProvenanceExact P tr.mst.hyb.base.principals
          tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries bundle with ⟨_, _, pqspkHon⟩
      rw [hPr] at hx; dsimp only at hx
      by_cases hId : ((match findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB with
          | some (_, pEntry) => !pEntry.corrupted | none => false) ||
          (findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB).isSome &&
            checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle &&
            pqspkHon) = true
      · simp only [hId, ↓reduceIte, pure_bind] at hx
        simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, _, _, _, _, _, _, hx⟩
        cases hSp : P.spqrInitSend _ _ with
        | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; rw [hx]
        | some _ =>
          rw [hSp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, hEq⟩; rw [hEq]
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, pure_bind] at hx
        simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, hx⟩
        cases hSp : P.spqrInitSend _ _ <;>
          (rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; rw [hx])

private theorem deadAndUnlatchedM5Dh1_preserves {S : Setup} (P : Primitives) (uIdx bIdx : ℕ)
    (uSk vSk : Bytes) (q : AuthQuery S) (tr : AuthM5G4TraceState S)
    (hD : deadAndUnlatchedM5Dh1 uIdx bIdx tr = true) :
    ∀ x ∈ support (authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr),
      deadAndUnlatchedM5Dh1 uIdx bIdx x.2 = true := by
  unfold deadAndUnlatchedM5Dh1 at hD
  rcases Bool.and_eq_true_iff.mp hD with ⟨hDead, hNotL⟩
  have hLF : tr.latchedDh1.contains (uIdx, bIdx) = false := by simpa using hNotL
  unfold deadAuthM5Dh1 at hDead
  cases hFP : tr.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hFP] at hDead; cases hDead
  | some up =>
    rcases up with ⟨u0, uEntry0⟩; rw [hFP] at hDead; dsimp only at hDead
    have hu0Mem := List.mem_of_find?_eq_some hFP
    have hu0Eq : u0 = uIdx := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hFP)
    subst hu0Eq
    have hOfEq : ∀ x : AuthResponse × AuthM5G4TraceState S,
        x.2.mst.hyb.base.principals = tr.mst.hyb.base.principals → x.2.latchedDh1 = tr.latchedDh1 →
        deadAndUnlatchedM5Dh1 u0 bIdx x.2 = true := fun x hP hL => by
      unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; rw [hP, hFP, hL, hLF]; simpa using hDead
    intro x hx
    cases q with
    | initPrin u =>
      unfold authM5G4TracePreStep fgPreAuthInitPrin1Key at hx
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
      cases hAny : tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)
      · have hNe : (u.val == u0) = false := by
          cases hEq : (u.val == u0)
          · rfl
          · have hT : tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = true :=
              List.any_eq_true.mpr ⟨(u0, uEntry0), hu0Mem, by rw [beq_iff_eq] at hEq ⊢; exact hEq.symm⟩
            rw [hAny] at hT; cases hT
        simp only [hAny, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, rfl⟩
        unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; dsimp only [List.find?]
        rw [hNe, hFP, hLF]; simpa using hDead
      · simp only [hAny, ↓reduceIte, StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, rfl, rfl⟩; exact hOfEq _ rfl rfl
    | corruptIK u =>
      unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hx
      have hLatchF : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
          tr.respRecs tr.latchedDh1).contains (u0, bIdx) = false := by
        cases hC : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
            tr.respRecs tr.latchedDh1).contains (u0, bIdx)
        · rfl
        · rw [List.contains_iff_mem, mem_latchDh1M5ForPrincipal_iff] at hC
          rcases hC with ⟨rfl, _, hBad⟩ | hMem
          · unfold badAuthM5Dh1At at hBad; rw [hFP] at hBad
            cases hB : tr.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) <;>
              (rw [hB] at hBad; simp [hDead] at hBad)
          · rw [List.contains_iff_mem.mpr hMem] at hLF; cases hLF
      cases hFU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        rw [hFU] at hx
        simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
        unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; rw [hFP, hLatchF]; simpa using hDead
      | some _ =>
        rw [hFU] at hx
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
        unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; dsimp only
        rw [hLatchF, find?_map_corrupt, hFP]; dsimp only [Option.map]; split_ifs <;> simp [hDead]
    | genSPK u j =>
      unfold authM5G4TracePreStep fgPreAuthGenSPK at hx
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
      split at hx
      · simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, rfl, rfl⟩; exact hOfEq _ rfl rfl
      · cases hF : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          rw [hF] at hx
          simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, rfl, rfl⟩; exact hOfEq _ rfl rfl
        | some _ =>
          rw [hF] at hx
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
            bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact hOfEq _ rfl rfl
    | sendOPK u i bundle m0 m1 =>
      unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
      by_cases hO : bundle.opkB?.isNone = true
      · simp only [hO, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hOfEq _ rfl rfl
      · simp only [hO, Bool.false_eq_true, ↓reduceIte] at hx
        exact hOfEq _ (authM5SendStep_preserves_prin_spk P (.sendOPK u i) u bundle m0 m1 tr x hx).1
          (authM5G4TraceSendStep_preserves_latched P (.sendOPK u i) u bundle m0 m1 tr x hx)
    | sendNoOPK u i bundle m0 m1 =>
      unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
      by_cases hO : bundle.opkB?.isSome = true
      · simp only [hO, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hOfEq _ rfl rfl
      · simp only [hO, Bool.false_eq_true, ↓reduceIte] at hx
        exact hOfEq _ (authM5SendStep_preserves_prin_spk P (.sendNoOPK u i) u bundle m0 m1 tr x hx).1
          (authM5G4TraceSendStep_preserves_latched P (.sendNoOPK u i) u bundle m0 m1 tr x hx)
    | recvOPK k j o msg =>
      unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hOfEq _ (authM5Step_recv_preserves_prin_spk P (.recvOPK k j o msg) (Or.inl rfl) tr.mst y hy).1 rfl
    | recvNoOPK k j l msg =>
      unfold authM5G4TracePreStep authM5G4TraceStep at hx; dsimp only at hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨y, hy, rfl⟩
      exact hOfEq _ (authM5Step_recv_preserves_prin_spk P (.recvNoOPK k j l msg) (Or.inr rfl) tr.mst y hy).1 rfl
    | genOPK _ _ _ =>
      unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hx
      split at hx
      · simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hOfEq _ rfl rfl
      · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩; exact hOfEq _ rfl rfl
    | roQuery _ | roRootQuery _ _ =>
      unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
        pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, rfl⟩; exact hOfEq _ rfl rfl
    | revealDhSecrets =>
      unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; exact hOfEq _ rfl rfl
    | registerKey sk =>
      unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hx
      cases hR : registerAdvKey P tr.mst.hyb.base.advKeys sk with
      | none =>
        rw [hR] at hx
        simp only [StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hOfEq _ rfl rfl
      | some _ =>
        rw [hR] at hx
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
            Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, ⟨_, rfl, rfl⟩, rfl⟩; exact hOfEq _ rfl rfl

private theorem findHonestPrincipal_erase_clear_take {S : Setup} (P : Primitives) (uIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (pk : Bytes) (hPrinLe : principals.length ≤ S.N_dh) :
    findHonestPrincipal P (((erasePrincipalsFg uIdx principals).map (fun (idx, e) =>
        (idx, clearTargetPrinSecSign uIdx idx e))).take S.N_dh) pk =
      (findHonestPrincipal P principals pk).map (fun (idx, e) =>
        (idx, clearTargetPrinSecSign uIdx idx (erasePrincipalEntryFg uIdx idx e))) := by
  have hT2 : (erasePrincipalsFg uIdx principals).take S.N_dh = erasePrincipalsFg uIdx principals :=
    List.take_of_length_le (by rw [erasePrincipalsFg_length]; exact hPrinLe)
  rw [findHonestPrincipal_take_map_clearTargetPrinSecSign, hT2, findHonestPrincipal_erasePrincipalsFg, Option.map_map]
  rfl

private theorem checkBundleProvenanceExact_erase_eq {S : Setup} (P : Primitives) (uIdx bIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (bundle : PreKeyBundleInput)
    (hPrinLe : principals.length ≤ S.N_dh) (hOpkLe : opkEntries.length ≤ S.N_dh) :
    checkBundleProvenanceExact P
        (((erasePrincipalsFg uIdx principals).map (fun (idx, e) => (idx,
            clearTargetPrinSecSign uIdx idx e))).take S.N_dh)
        (eraseSpkBundlesFg S bIdx spkBundles) (opkEntries.take S.N_dh) bundle =
      checkBundleProvenanceExact P principals spkBundles opkEntries bundle := by
  rw [List.take_of_length_le hOpkLe]
  unfold checkBundleProvenanceExact
  rw [findHonestPrincipal_erase_clear_take P uIdx principals bundle.ikB hPrinLe]
  cases findHonestPrincipal P principals bundle.ikB with
  | none => rfl
  | some kp =>
    rcases kp with ⟨k, _⟩; dsimp only [Option.map]
    have hSpkAny : ∀ (p : SpkBundleEntry → Bool), (∀ idx b, p (eraseSpkBundleEntryFg S bIdx idx b) = p b) →
        (eraseSpkBundlesFg S bIdx spkBundles).any (fun ((u, _), b) => u == k && p b) =
          spkBundles.any (fun ((u, _), b) => u == k && p b) := fun p hp => by
      unfold eraseSpkBundlesFg; rw [List.any_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_def]; rw [hp]
    rw [hSpkAny (fun b => b.spkPk == bundle.spkB) (fun _ _ => by simp [eraseSpkBundleEntryFg_spkPk]),
      hSpkAny (fun b => b.pqspkPk == bundle.pqspkB) (fun _ _ => by unfold eraseSpkBundleEntryFg; split_ifs <;> rfl)]

private theorem checkBundleSpkHonIdeal_erase_eq {S : Setup} (P : Primitives) (uIdx bIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) (hPrinLe : principals.length ≤ S.N_dh) (hSpkLe : spkBundles.length ≤ S.N_dh) :
    checkBundleSpkHonIdeal P
        (((erasePrincipalsFg uIdx principals).map (fun (idx, e) => (idx,
            clearTargetPrinSecSign uIdx idx e))).take S.N_dh)
        ((eraseSpkBundlesFg S bIdx spkBundles).take S.N_dh) bundle =
      checkBundleSpkHonIdeal P principals spkBundles bundle := by
  have hTakeS : (eraseSpkBundlesFg S bIdx spkBundles).take S.N_dh = eraseSpkBundlesFg S bIdx spkBundles :=
    List.take_of_length_le (by rw [eraseSpkBundlesFg_length]; exact hSpkLe)
  rw [hTakeS]
  unfold checkBundleSpkHonIdeal
  rw [findHonestPrincipal_erase_clear_take P uIdx principals bundle.ikB hPrinLe]
  cases findHonestPrincipal P principals bundle.ikB with
  | none => rfl
  | some kp =>
    rcases kp with ⟨k, pEntry⟩; dsimp only [Option.map]
    rw [clearTargetPrinSecSign_corrupted, erasePrincipalEntryFg_corrupted]
    unfold eraseSpkBundlesFg; rw [List.any_map]
    congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_def]; rw [eraseSpkBundleEntryFg_spkPk]

private theorem fgM5Recv_inv_mono {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {uIdx bIdx : ℕ} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32}
    {remT remT' remS remS' remR remR' : ℕ}
    {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR tr st)
    (hT : remT' ≤ remT) (hS : remS' ≤ remS) (hR : remR' ≤ remR) :
    FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT' remS' remR' tr st := by
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache,
    hRootCache, hFgLen, hRootLen, hAdvRoLen, hAdvKeysLen, hSendLen, hIdealLen, hRespLen,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  exact ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache, hRootCache,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩

private theorem fgM5Recv_notCorrSim {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {uIdx bIdx : ℕ} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32} {remT remS remR : ℕ}
    {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT remS remR tr st) :
    deadAuthM5Dh1 uIdx tr = false ∧ isTargetPrinCorrupted uIdx st.sim = false := by
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLatchF⟩
  have hDeadF : deadAuthM5Dh1 uIdx tr = false := by
    unfold deadAndUnlatchedM5Dh1 at hDF; rw [hLatchF, Bool.not_false, Bool.and_true] at hDF; exact hDF
  refine ⟨hDeadF, ?_⟩
  rw [hSimEq, isTargetPrinCorrupted_clearAuthSecSign]
  unfold isTargetPrinCorrupted; rw [hBaseRel.principals_eq]
  simp only [erasePrincipalsOptFg, ↓reduceIte, find?_idx_erasePrincipalsFg]
  unfold deadAuthM5Dh1 at hDeadF
  cases hF : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == uIdx) with
  | none => rfl
  | some p => rw [hF] at hDeadF; rcases p with ⟨_, e⟩; simpa using hDeadF

private theorem fgM5Recv_prinFind {S : Setup} {uIdx : ℕ}
    {stGhost : FgAuthSimState S} {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hSimEq : st.sim = clearAuthSecSign uIdx stGhost)
    (hPrinEq : stGhost.base.principals = erasePrincipalsOptFg true uIdx tr.mst.hyb.base.principals)
    (v : ℕ) :
    st.sim.base.principals.find? (fun (idx, _) => idx == v) =
      (tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == v)).map
        (fun (idx, e) => (idx, clearTargetPrinSecSign uIdx idx (erasePrincipalEntryFg uIdx idx e))) := by
  rw [hSimEq, clearAuthSecSign_base_principals, find?_idx_map_clearTargetPrinSecSign, hPrinEq]
  simp only [erasePrincipalsOptFg, ↓reduceIte, find?_idx_erasePrincipalsFg, Option.map_map]; rfl

private theorem fgM5Recv_findHonClear {S : Setup} {P : Primitives} {uIdx : ℕ}
    {stGhost : FgAuthSimState S} {tr : AuthM5G4TraceState S} {st : FgAuthM5RecvSimState S}
    (hSimEq : st.sim = clearAuthSecSign uIdx stGhost)
    (hPrinEq : stGhost.base.principals = erasePrincipalsOptFg true uIdx tr.mst.hyb.base.principals)
    (hPrinLen : tr.mst.hyb.base.principals.length ≤ S.N_dh) (pk : Bytes) :
    findHonestPrincipal P (st.sim.base.principals.take S.N_dh) pk =
      (findHonestPrincipal P tr.mst.hyb.base.principals pk).map
        (fun (idx, e) => (idx, clearTargetPrinSecSign uIdx idx (erasePrincipalEntryFg uIdx idx e))) := by
  rw [hSimEq, clearAuthSecSign_base_principals, hPrinEq]
  simp only [erasePrincipalsOptFg, ↓reduceIte]
  exact findHonestPrincipal_erase_clear_take P uIdx tr.mst.hyb.base.principals pk hPrinLen

private theorem fgAuthM5RecvStepCoupling_prin (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (_hbLt : bIdx < S.N_spk_tot)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st)
    (_hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (_hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r tr', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = true → 𝒟[k1 (r, tr')] {true} = 0)
    (hHaltCont : ∀ r st', isTargetPrinCorrupted uIdx st'.sim = true →
      𝒟[k2 (r, st')] {true} =
        𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st') ==
          P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true})
    (hq : q matches .initPrin .. ∨ q matches .corruptIK ..) :
    𝒟[authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvStepHaltPure P uSk P.isValidDhTriple uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q st >>= k2] {true} := by
  have hInv0 := hInv
  obtain ⟨hDeadF, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache,
    hRootCache, hFgLen, hRootLen, hAdvRoLen, hAdvKeysLen, hSendLen, hIdealLen, hRespLen,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hPrinEq := hBaseRel.principals_eq
  unfold fgAuthM5RecvStepHaltPure
  simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | initPrin u =>
    have hPrinAnyEq : st.sim.base.principals.any (fun (idx, _) => idx == u.val) =
        tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) := by
      rw [hSimEq, clearAuthSecSign_base_principals, List.any_map]
      have hFn : (fun (x : Nat × PrincipalEntry) => x.1 == u.val) ∘
          (fun ((idx, e) : Nat × PrincipalEntry) => (idx, clearTargetPrinSecSign uIdx idx e)) =
          (fun (x : Nat × PrincipalEntry) => x.1 == u.val) := rfl
      rw [hFn, hPrinEq]; simp only [erasePrincipalsOptFg, ↓reduceIte, any_idx_erasePrincipalsFg]
    unfold authM5G4TracePreStep fgPreAuthInitPrin1Key fgAuthM5RecvStepPure fgAuthInitPrin1KeyPure
    simp only [StateT.run_bind, StateT.run_get, Bool.true_and, hPrinAnyEq, bind_assoc, pure_bind]
    cases hAny : tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hFinishInit : ∀ (sk0 : Bytes) (hLen0 : sk0.length = 32)
          (hTgtSk : (u.val == uIdx) = true → sk0 = uSk),
          let entry1 : PrincipalEntry := {
            secIKA0 := sk0, ikAPk := P.x25519Base sk0,
            secIKAsign := sk0, ikSignPk := P.x25519Base sk0, corrupted := false }
          let entryG : PrincipalEntry := erasePrincipalEntryFg uIdx u.val entry1
          𝒟[k1 (.initPrinResp (P.x25519Base sk0) (P.x25519Base sk0), { tr with
              mst := { tr.mst with hyb := { tr.mst.hyb with base := { tr.mst.hyb.base with
                principals := (u.val, entry1) :: tr.mst.hyb.base.principals } } } })] {true} ≤
          𝒟[k2 (.initPrinResp (P.x25519Base sk0) (P.x25519Base sk0), { st with
              sim := { st.sim with base := { st.sim.base with
                principals := (u.val, clearTargetPrinSecSign uIdx u.val entryG) ::
                  st.sim.base.principals } } })] {true} := by
        intro sk0 hLen0 hTgtSk entry1 entryG
        let stGhost' : FgAuthSimState S :=
          { stGhost with base := { stGhost.base with
              principals := (u.val, entryG) :: stGhost.base.principals } }
        refine hCont _ _ _ ?_ ⟨stGhost', ?_, ⟨hBaseRel.secb_eq, ?_, hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hIdealEq, hSendEq, hRespEq, hAdvEq, hCache, hRootCache,
          by dsimp [stGhost']; omega, by dsimp [stGhost']; omega, by dsimp; omega, by dsimp; omega,
          by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
          by simp [isAuthRecvQuery]; omega,
          ⟨(validPrincipals_cons S u entry1 tr.mst.hyb.base.principals hValidEc.1 hAny).1,
            hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2⟩,
          ?_, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
        · unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1 at hDF ⊢
          dsimp only [List.find?]; cases hE : (u.val == uIdx)
          · exact hDF
          · rfl
        · rw [hSimEq]; simp only [stGhost', clearAuthSecSign, clearAuthSecSignBase, List.map_cons]
        · dsimp only [stGhost']; rw [hPrinEq]; unfold erasePrincipalsOptFg; rfl
        · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
          · exact ⟨hLen0, rfl, rfl, hTgtSk⟩
          · exact hPrins kv hMem
      by_cases hTgt : (u.val == uIdx) = true
      · simp only [hTgt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, evalDist_sampleScalar32_const]
        simpa only [erasePrincipalEntryFg, clearTargetPrinSecSign, hTgt, ↓reduceIte] using
          hFinishInit uSk huSk (fun _ => rfl)
      · have hTgtF : (u.val == uIdx) = false := Bool.eq_false_iff.mpr hTgt
        simp only [hTgtF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun sk0 hSk0 => ?_)
        simpa only [erasePrincipalEntryFg, clearTargetPrinSecSign, hTgtF, Bool.false_eq_true,
          ↓reduceIte] using
          hFinishInit sk0 (length_of_mem_support_sampleScalar32 hSk0) (fun h => by rw [hTgtF] at h; cases h)
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact hCont .noneResp tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  | corruptIK u =>
    have hPrinFind := fgM5Recv_prinFind hSimEq hPrinEq u.val
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure
      AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      hPrinFind, bind_assoc, pure_bind]
    cases hFU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]
      have hNotL : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
          tr.respRecs tr.latchedDh1).contains (uIdx, bIdx) = false := by
        cases hC : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
            tr.respRecs tr.latchedDh1).contains (uIdx, bIdx)
        · rfl
        · rw [List.contains_iff_mem, mem_latchDh1M5ForPrincipal_iff] at hC
          rcases hC with ⟨rfl, _, hB⟩ | hM
          · unfold badAuthM5Dh1At at hB; rw [hFU] at hB; cases hB
          · rw [List.contains_iff_mem.mpr hM] at hLatchF; cases hLatchF
      exact hCont .noneResp _ st
        (by unfold deadAndUnlatchedM5Dh1; exact Bool.and_eq_false_iff.mpr (Or.inl hDeadF))
        ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache, hRootCache,
          by omega, by omega, by dsimp; omega, by dsimp; omega,
          by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
          by simp [isAuthRecvQuery]; omega,
          hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hNotL⟩
    | some pu =>
      rcases pu with ⟨u0, uEntry⟩; dsimp only [Option.map]
      have hu0 : u0 = u.val := beq_iff_eq.mp (List.find?_some
        (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      by_cases hT : (u.val == uIdx) = true
      · have huEq : u.val = uIdx := beq_iff_eq.mp hT
        have hCorrSim' : isTargetPrinCorrupted uIdx
            { st.sim with base := { st.sim.base with principals :=
              (st.sim.base.principals.map (fun (idx, e) =>
                if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))) } } = true := by
          unfold isTargetPrinCorrupted; dsimp only
          rw [find?_map_corrupt, ← huEq, hPrinFind, hFU]; dsimp only [Option.map]; rw [hu0]; simp
        have hBadEq : pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
            (P.x25519Base uSk) (P.x25519Base vSk)
            { st with sim := { st.sim with base := { st.sim.base with principals :=
                (st.sim.base.principals.map (fun (idx, e) =>
                  if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))) } } } =
            pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
              (P.x25519Base uSk) (P.x25519Base vSk) st := by
          unfold pureExtractCdhFromAuthM5Recv; dsimp only
          have hInitEq : initSendRecDh1Cand S P
              (st.sim.base.principals.map (fun (idx, e) =>
                if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)))
              st.sim.base.spkBundles st.sim.advKeyPows =
              initSendRecDh1Cand S P st.sim.base.principals st.sim.base.spkBundles st.sim.advKeyPows := by
            funext rec; unfold initSendRecDh1Cand lookupSenderIkPk; rw [find?_map_corrupt]
            cases st.sim.base.principals.find? (fun (idx, _) => idx == rec.1) with
            | none => rfl
            | some p => rcases p with ⟨idx, e⟩; dsimp only [Option.map]; split_ifs <;> rfl
          rw [hInitEq]
        by_cases hBad : badAuthM5Dh1At P (max tr.mst.hyb.base.advKeys.length tr.advRoLog.length)
            u.val bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs = true
        · have hBadQ : badAuthM5Dh1At P b.q_total uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs
              tr.respRecs = true := by
            rw [← huEq]; unfold badAuthM5Dh1At at hBad ⊢; rw [hFU] at hBad ⊢
            cases hFB : tr.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
            | none => rw [hFB] at hBad; cases hBad
            | some bp =>
              rw [hFB] at hBad; dsimp only at hBad ⊢
              rw [List.take_of_length_le (by rw [List.length_map]; exact Nat.le_max_left _ _),
                List.take_of_length_le (Nat.le_max_right _ _)] at hBad
              rw [List.take_of_length_le (by rw [List.length_map]; omega),
                List.take_of_length_le (by omega)]
              exact hBad
          rw [hHaltCont _ _ hCorrSim', hBadEq,
            pureExtractCdhFromAuthM5Recv_wins_of_bad b P hP uIdx bIdx uSk vSk huSk hvSk
              (remT + 1) remS remR tr st hInv0 hBadQ]
          simp [MeasureTheory.prob_le_one]
        · have hNotL : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
              tr.respRecs tr.latchedDh1).contains (uIdx, bIdx) = false := by
            cases hC : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
                tr.respRecs tr.latchedDh1).contains (uIdx, bIdx)
            · rfl
            · rw [List.contains_iff_mem, mem_latchDh1M5ForPrincipal_iff] at hC
              rcases hC with ⟨_, _, hB⟩ | hM
              · exact False.elim (hBad hB)
              · rw [List.contains_iff_mem.mpr hM] at hLatchF; cases hLatchF
          have hDead' : deadAndUnlatchedM5Dh1 uIdx bIdx
              { tr with
                mst := { tr.mst with hyb := { tr.mst.hyb with base := { tr.mst.hyb.base with
                  principals := tr.mst.hyb.base.principals.map (fun (idx, e) =>
                    if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) } } }
                latchedDh1 := latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog
                  tr.sendRecs tr.respRecs tr.latchedDh1 } = true := by
            unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; rw [hNotL, Bool.not_false, Bool.and_true]
            dsimp only; rw [find?_map_corrupt, ← huEq, hFU]; dsimp only [Option.map]; rw [hu0]; simp
          rw [hDeadCont _ _ hDead']; exact bot_le
      · have hNe : uIdx ≠ u.val := Ne.symm (beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hT))
        have hu0Ne : (u0 == uIdx) = false := by rw [hu0]; exact Bool.eq_false_iff.mpr hT
        have hClearE : clearTargetPrinSecSign uIdx u0 (erasePrincipalEntryFg uIdx u0 uEntry) = uEntry := by
          unfold clearTargetPrinSecSign erasePrincipalEntryFg; simp [hu0Ne]
        rw [hClearE]
        have hNotL : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
            tr.respRecs tr.latchedDh1).contains (uIdx, bIdx) = false := by
          cases hC : (latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog tr.sendRecs
              tr.respRecs tr.latchedDh1).contains (uIdx, bIdx)
          · rfl
          · rw [List.contains_iff_mem, mem_latchDh1M5ForPrincipal_iff] at hC
            rcases hC with ⟨hEq, _, _⟩ | hM
            · exact False.elim (hNe hEq)
            · rw [List.contains_iff_mem.mpr hM] at hLatchF; cases hLatchF
        let principals1' := tr.mst.hyb.base.principals.map (fun (idx, e) =>
          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
        let stGhost' : FgAuthSimState S :=
          { stGhost with base := { stGhost.base with principals :=
              (stGhost.base.principals.map (fun (idx, e) =>
                if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))) } }
        have hDeadF' : deadAndUnlatchedM5Dh1 uIdx bIdx
            { tr with
              mst := { tr.mst with hyb := { tr.mst.hyb with base := { tr.mst.hyb.base with
                principals := principals1' } } }
              latchedDh1 := latchDh1M5ForPrincipal S P u.val tr.mst.hyb.base tr.advRoLog
                tr.sendRecs tr.respRecs tr.latchedDh1 } = false := by
          unfold deadAndUnlatchedM5Dh1 deadAuthM5Dh1; rw [hNotL, Bool.not_false, Bool.and_true]
          dsimp only [principals1']; rw [find?_map_corrupt]; unfold deadAuthM5Dh1 at hDeadF
          cases hF0 : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == uIdx) with
          | none => rfl
          | some p0 =>
            rw [hF0] at hDeadF; rcases p0 with ⟨idx0, e0⟩
            have hidx0 : idx0 = uIdx := beq_iff_eq.mp (List.find?_some
              (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hF0)
            have hNe0 : (idx0 == u.val) = false := by rw [hidx0]; exact beq_eq_false_iff_ne.mpr hNe
            dsimp only [Option.map]; rw [hNe0]; exact hDeadF
        refine hCont _ _ _ hDeadF' ⟨stGhost', ?_, ⟨hBaseRel.secb_eq, ?_, hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hIdealEq, hSendEq, hRespEq, hAdvEq, hCache, hRootCache,
          by dsimp [stGhost']; omega, by dsimp [stGhost']; omega, by dsimp; omega, by dsimp; omega,
          by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
          by simp [isAuthRecvQuery]; omega,
          ⟨(validPrincipals_map_corrupted S P u.val tr.mst.hyb.base.principals hValidEc.1).1,
            hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2⟩,
          ?_, hSpks, hOpks, hSess, hSigBudget, hNotL⟩
        · rw [hSimEq]; simp only [stGhost', clearAuthSecSign, clearAuthSecSignBase, List.map_map]
          congr 1; congr 1; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_def]
          unfold clearTargetPrinSecSign; split_ifs <;> rfl
        · dsimp only [stGhost']; rw [hPrinEq]
          simp only [erasePrincipalsOptFg, ↓reduceIte, erasePrincipalsFg, List.map_map]
          congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_def]
          unfold erasePrincipalEntryFg; split_ifs <;> rfl
        · intro kv hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
          have hP0 := hPrins (idx, e) heMem
          by_cases h1 : (idx == u.val) = true <;> simp only [h1, ↓reduceIte, Bool.false_eq_true] at hEq <;>
            (subst hEq; exact hP0)
  | _ => simp at hq

private theorem fgAuthM5RecvStepCoupling_genSPK (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (_hbLt : bIdx < S.N_spk_tot)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st)
    (_hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (_hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (_hDeadCont : ∀ r tr', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = true → 𝒟[k1 (r, tr')] {true} = 0)
    (_hHaltCont : ∀ r st', isTargetPrinCorrupted uIdx st'.sim = true →
      𝒟[k2 (r, st')] {true} =
        𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st') ==
          P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true})
    (hq : q matches .genSPK ..) :
    𝒟[authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvStepHaltPure P uSk P.isValidDhTriple uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q st >>= k2] {true} := by
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache,
    hRootCache, hFgLen, hRootLen, hAdvRoLen, hAdvKeysLen, hSendLen, hIdealLen, hRespLen,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hPrinEq := hBaseRel.principals_eq
  have hSpkEq := hBaseRel.spkBundles_eq
  have hUnch : ∀ r, 𝒟[k1 (r, tr)] {true} ≤ 𝒟[k2 (r, st)] {true} := fun r =>
    hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  unfold fgAuthM5RecvStepHaltPure
  simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | genSPK u j =>
    have hSpkAnyEq : st.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) =
        tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) := by
      rw [hSimEq, clearAuthSecSign_base_spkBundles, hSpkEq, any_idx_eraseSpkBundlesFg]
    have hPrinFind := fgM5Recv_prinFind hSimEq hPrinEq u.val
    unfold authM5G4TracePreStep fgPreAuthGenSPK fgAuthM5RecvStepPure fgAuthGenSPK1KeyPure
      AuthDh3.fgAuthStepPure
    simp only [StateT.run_bind, StateT.run_get, Bool.true_and, hSpkAnyEq, hPrinFind, bind_assoc,
      pure_bind]
    cases hAny : tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hFU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        by_cases hT : (u.val == uIdx) = true <;>
          (simp only [hT, ↓reduceIte, Bool.false_eq_true, Option.map_none, StateT.run_pure,
            pure_bind]; exact hUnch .noneResp)
      | some pu =>
        rcases pu with ⟨u0, uEntry⟩; dsimp only [Option.map]
        have huMem := List.mem_of_find?_eq_some hFU
        have hu0 : u0 = u.val := beq_iff_eq.mp (List.find?_some
          (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
        have hSignKey : ∀ (hT : (u.val == uIdx) = true), uEntry.secIKAsign = uSk := fun hT => by
          rw [(hPrins (u0, uEntry) huMem).2.2.1]
          exact (hPrins (u0, uEntry) huMem).2.2.2 (by rw [hu0]; exact hT)
        have hBudgetPos : ∀ (hT : (u.val == uIdx) = true), 0 < st.sigBudget := fun hT => by
          let dummyB : SpkBundleEntry :=
            { spkSk := [], spkPk := [], spkSig := [], pqspkSk := [], pqspkPk := [], pqspkSig := [] }
          have hLen := bundleSignedMessages_length_add_two_le S u j dummyB
            tr.mst.hyb.base.spkBundles hValidEc.2.1 hAny
          rw [beq_iff_eq.mp hT] at hLen; omega
        have hFinishSpk : ∀ (spkSk signSk : Bytes) (hSpkLen : spkSk.length = 32)
            (hSpkTgt : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = true → spkSk = vSk)
            (budget' : ℕ)
            (hBud : ∀ bE : SpkBundleEntry, 2 * min S.N_spk_tot S.N_recv ≤
              (bundleSignedMessages uIdx (((u.val, j.val), bE) :: tr.mst.hyb.base.spkBundles)).length +
                2 * budget')
            (rSpk seedKem rPq : Bytes),
            let pq := P.kemKeyGen seedKem
            let bEntry : SpkBundleEntry := {
              spkSk := spkSk, spkPk := P.x25519Base spkSk,
              spkSig := P.sigSign signSk (encodeEC (P.x25519Base spkSk)) rSpk,
              pqspkSk := pq.2, pqspkPk := pq.1,
              pqspkSig := P.sigSign signSk (encodeKEM pq.1) rPq }
            let bundleOut : PreKeyBundleInput := {
              ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
              spkSig := bEntry.spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
              pqspkB := pq.1, pqspkSig := bEntry.pqspkSig }
            let bEntryE : SpkBundleEntry := eraseSpkBundleEntryFg S bIdx (u.val, j.val) bEntry
            𝒟[k1 (.bundleResp bundleOut,
                { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base := { tr.mst.hyb.base with
                    spkBundles := ((u.val, j.val), bEntry) :: tr.mst.hyb.base.spkBundles } } } })] {true} ≤
            𝒟[k2 (.bundleResp bundleOut,
                { st with
                  sim := { st.sim with base := { st.sim.base with
                    spkBundles := ((u.val, j.val), bEntryE) :: st.sim.base.spkBundles } }
                  sigBudget := budget' })] {true} := by
          intro spkSk signSk hSpkLen hSpkTgt budget' hBud rSpk seedKem rPq pq bEntry bundleOut bEntryE
          let stGhost' : FgAuthSimState S :=
            { stGhost with base := { stGhost.base with
                spkBundles := ((u.val, j.val), bEntryE) :: stGhost.base.spkBundles } }
          refine hCont _ _ _ hDF ⟨stGhost', by rw [hSimEq]; rfl,
            ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, ?_, hBaseRel.opkEntries_eq,
              hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
              hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
            hIdealEq, hSendEq, hRespEq, hAdvEq, hCache, hRootCache,
            by dsimp [stGhost']; omega, by dsimp [stGhost']; omega, by dsimp; omega, by dsimp; omega,
            by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
            by simp [isAuthRecvQuery]; omega,
            ⟨hValidEc.1, (validSpkBundles_cons S u j bEntry tr.mst.hyb.base.spkBundles
              hValidEc.2.1 hAny).1, hValidEc.2.2⟩,
            hPrins, ?_, hOpks, hSess, hBud bEntry, hLatchF⟩
          · dsimp only [stGhost']; rw [hSpkEq]; rfl
          · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
            · exact ⟨hSpkLen, rfl, hSpkTgt⟩
            · exact hSpks kv hMem
        have hSampleTail : ∀ (signSk : Bytes) (budget' : ℕ)
            (hBud : ∀ bE : SpkBundleEntry, 2 * min S.N_spk_tot S.N_recv ≤
              (bundleSignedMessages uIdx (((u.val, j.val), bE) :: tr.mst.hyb.base.spkBundles)).length +
                2 * budget'),
            ∀ (spkSk : Bytes) (hSpkLen : spkSk.length = 32)
              (hSpkTgt : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = true → spkSk = vSk),
              𝒟[sampleRandom64 >>= fun rSpk => sampleRandom64 >>= fun seedKem =>
                sampleRandom64 >>= fun rPq =>
                  let pq := P.kemKeyGen seedKem
                  let bEntry : SpkBundleEntry := {
                    spkSk := spkSk, spkPk := P.x25519Base spkSk,
                    spkSig := P.sigSign signSk (encodeEC (P.x25519Base spkSk)) rSpk,
                    pqspkSk := pq.2, pqspkPk := pq.1,
                    pqspkSig := P.sigSign signSk (encodeKEM pq.1) rPq }
                  let bundleOut : PreKeyBundleInput := {
                    ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
                    spkSig := bEntry.spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
                    pqspkB := pq.1, pqspkSig := bEntry.pqspkSig }
                  k1 (.bundleResp bundleOut,
                    { tr with mst := { tr.mst with hyb := { tr.mst.hyb with base := { tr.mst.hyb.base with
                        spkBundles := ((u.val, j.val), bEntry) :: tr.mst.hyb.base.spkBundles } } } })] {true} ≤
              𝒟[sampleRandom64 >>= fun rSpk => sampleRandom64 >>= fun seedKem =>
                sampleRandom64 >>= fun rPq =>
                  let pq := P.kemKeyGen seedKem
                  let bEntry : SpkBundleEntry := {
                    spkSk := spkSk, spkPk := P.x25519Base spkSk,
                    spkSig := P.sigSign signSk (encodeEC (P.x25519Base spkSk)) rSpk,
                    pqspkSk := pq.2, pqspkPk := pq.1,
                    pqspkSig := P.sigSign signSk (encodeKEM pq.1) rPq }
                  let bundleOut : PreKeyBundleInput := {
                    ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := P.x25519Base spkSk,
                    spkSig := bEntry.spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
                    pqspkB := pq.1, pqspkSig := bEntry.pqspkSig }
                  k2 (.bundleResp bundleOut,
                    { st with
                      sim := { st.sim with base := { st.sim.base with
                        spkBundles := ((u.val, j.val), eraseSpkBundleEntryFg S bIdx (u.val, j.val) bEntry) ::
                          st.sim.base.spkBundles } }
                      sigBudget := budget' })] {true} := fun signSk budget' hBud spkSk hSpkLen hSpkTgt =>
          evalDist_bind_true_mono_of_support sampleRandom64 _ _ (fun rSpk _ =>
            evalDist_bind_true_mono_of_support sampleRandom64 _ _ (fun seedKem _ =>
              evalDist_bind_true_mono_of_support sampleRandom64 _ _ (fun rPq _ =>
                hFinishSpk spkSk signSk hSpkLen hSpkTgt budget' hBud rSpk seedKem rPq)))
        by_cases hT : (u.val == uIdx) = true
        · have hBZero : (st.sigBudget == 0) = false :=
            beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (hBudgetPos hT))
          have hSignU := hSignKey hT
          have hBudT : ∀ bE : SpkBundleEntry, 2 * min S.N_spk_tot S.N_recv ≤
              (bundleSignedMessages uIdx (((u.val, j.val), bE) :: tr.mst.hyb.base.spkBundles)).length +
                2 * (st.sigBudget - 1) := fun _ => by
            rw [beq_iff_eq.mp hT, bundleSignedMessages_cons_eq, List.length_cons, List.length_cons]
            have := hBudgetPos hT; omega
          simp only [hT, ↓reduceIte, hBZero, Bool.false_eq_true, clearTargetPrinSecSign_ikAPk,
            erasePrincipalEntryFg_ikAPk, hSignU]
          by_cases hTgtB : (spkBundleFlatIdx S u j == bIdx) = true
          · have hTgtVal : FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) = bIdx := by
              simpa [FgGapDh.spkBundleFlatIdxVal, spkBundleFlatIdx] using beq_iff_eq.mp hTgtB
            have hTgtB' : (FgGapDh.spkBundleFlatIdx S u j == bIdx) = true := hTgtB
            simp only [hTgtB, hTgtB', ↓reduceIte, sampleKemKeyGen, StateT.run_bind, StateT.run_monadLift,
              monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            rw [evalDist_sampleScalar32_const]
            simpa only [eraseSpkBundleEntryFg, hTgtVal, beq_self_eq_true, ↓reduceIte] using
              hSampleTail uSk (st.sigBudget - 1) hBudT vSk hvSk (fun _ => rfl)
          · have hTgtBF : (spkBundleFlatIdx S u j == bIdx) = false := Bool.eq_false_iff.mpr hTgtB
            have hTgtBF' : (FgGapDh.spkBundleFlatIdx S u j == bIdx) = false := hTgtBF
            have hTgtValNe : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false := by
              simpa [spkBundleFlatIdxVal, spkBundleFlatIdx] using hTgtBF
            have hTgtValNeFg : (FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false := hTgtValNe
            simp only [hTgtBF, hTgtBF', Bool.false_eq_true, ↓reduceIte, sampleKemKeyGen,
              StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind]
            refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun spkSk hSpk => ?_)
            simpa only [eraseSpkBundleEntryFg, hTgtValNeFg, Bool.false_eq_true, ↓reduceIte] using
              hSampleTail uSk (st.sigBudget - 1) hBudT spkSk (length_of_mem_support_sampleScalar32 hSpk)
                (fun h => by rw [hTgtValNe] at h; cases h)
        · have hu0Ne : (u0 == uIdx) = false := by rw [hu0]; exact Bool.eq_false_iff.mpr hT
          have hClearE : clearTargetPrinSecSign uIdx u0 (erasePrincipalEntryFg uIdx u0 uEntry) = uEntry := by
            unfold clearTargetPrinSecSign erasePrincipalEntryFg; simp [hu0Ne]
          have hBudF : ∀ bE : SpkBundleEntry, 2 * min S.N_spk_tot S.N_recv ≤
              (bundleSignedMessages uIdx (((u.val, j.val), bE) :: tr.mst.hyb.base.spkBundles)).length +
                2 * st.sigBudget := fun _ => by
            rw [bundleSignedMessages_cons_of_ne uIdx u.val j.val _ _ (Bool.eq_false_iff.mpr hT)]
            exact hSigBudget
          simp only [hT, Bool.false_eq_true, ↓reduceIte, hClearE]
          by_cases hTgtB : (spkBundleFlatIdx S u j == bIdx) = true
          · have hTgtVal : FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) = bIdx := by
              simpa [FgGapDh.spkBundleFlatIdxVal, spkBundleFlatIdx] using beq_iff_eq.mp hTgtB
            simp only [hTgtB, ↓reduceIte, sampleKemKeyGen, StateT.run_bind, StateT.run_monadLift,
              monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            rw [evalDist_sampleScalar32_const]
            simpa only [eraseSpkBundleEntryFg, hTgtVal, beq_self_eq_true, ↓reduceIte] using
              hSampleTail uEntry.secIKAsign st.sigBudget hBudF vSk hvSk (fun _ => rfl)
          · have hTgtBF : (spkBundleFlatIdx S u j == bIdx) = false := Bool.eq_false_iff.mpr hTgtB
            have hTgtValNe : (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false := by
              simpa [spkBundleFlatIdxVal, spkBundleFlatIdx] using hTgtBF
            have hTgtValNeFg : (FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false := hTgtValNe
            simp only [hTgtBF, Bool.false_eq_true, ↓reduceIte, sampleKemKeyGen,
              StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind]
            refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun spkSk hSpk => ?_)
            simpa only [eraseSpkBundleEntryFg, hTgtValNeFg, Bool.false_eq_true, ↓reduceIte] using
              hSampleTail uEntry.secIKAsign st.sigBudget hBudF spkSk (length_of_mem_support_sampleScalar32 hSpk)
                (fun h => by rw [hTgtValNe] at h; cases h)
    · by_cases hT : (u.val == uIdx) = true <;>
        (simp only [hT, ↓reduceIte, Bool.false_eq_true, StateT.run_pure, pure_bind];
         exact hUnch .noneResp)
  | _ => simp at hq

private theorem fgAuthM5RecvStepCoupling_simple (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (_hbLt : bIdx < S.N_spk_tot)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st)
    (_hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (_hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (_hDeadCont : ∀ r tr', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = true → 𝒟[k1 (r, tr')] {true} = 0)
    (_hHaltCont : ∀ r st', isTargetPrinCorrupted uIdx st'.sim = true →
      𝒟[k2 (r, st')] {true} =
        𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st') ==
          P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true})
    (hq : q matches .genOPK .. ∨ q matches .roQuery .. ∨ q matches .roRootQuery .. ∨ q matches .revealDhSecrets ∨ q matches .registerKey ..) :
    𝒟[authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvStepHaltPure P uSk P.isValidDhTriple uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q st >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache,
    hRootCache, hFgLen, hRootLen, hAdvRoLen, hAdvKeysLen, hSendLen, hIdealLen, hRespLen,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hUnch : ∀ r, 𝒟[k1 (r, tr)] {true} ≤ 𝒟[k2 (r, st)] {true} := fun r =>
    hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  unfold fgAuthM5RecvStepHaltPure
  simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | genOPK u j o =>
    have hOpkAnyEq : st.sim.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) =
        tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) := by
      rw [hSimEq, clearAuthSecSign_base_opkEntries, hBaseRel.opkEntries_eq]
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure
      AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      hOpkAnyEq, bind_assoc, pure_bind]
    cases hAny : tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun opkSk hSk => ?_)
      have hLen := length_of_mem_support_sampleScalar32 hSk
      let oEntry : OpkEntry := { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }
      let stGhost' : FgAuthSimState S :=
        { stGhost with base := { stGhost.base with
            opkEntries := ((u.val, j.val, o.val), oEntry) :: stGhost.base.opkEntries } }
      refine hCont _ _ _ hDF ⟨stGhost', by rw [hSimEq]; rfl,
        ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
          by dsimp [stGhost']; rw [hBaseRel.opkEntries_eq], hBaseRel.sessions_eq,
          hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq,
          hBaseRel.usedKyberTriples_eq⟩,
        hIdealEq, hSendEq, hRespEq, hAdvEq, hCache, hRootCache,
        by dsimp [stGhost']; omega, by dsimp [stGhost']; omega, by dsimp; omega, by dsimp; omega,
        by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
        by simp [isAuthRecvQuery]; omega,
        ⟨hValidEc.1, hValidEc.2.1, (validOpkEntries_cons S u j o oEntry tr.mst.hyb.base.opkEntries
          hValidEc.2.2.1 hAny).1, hValidEc.2.2.2⟩,
        hPrins, hSpks, ?_, hSess, hSigBudget, hLatchF⟩
      intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
      · exact ⟨hLen, rfl⟩
      · exact hOpks kv hMem
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch .noneResp
  | roQuery secrets =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure
      AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind]
    rw [hSimEq]
    have hRoClear : fgRoQueryAuthPure P P.isValidDhTriple b.q_total secrets
        (clearAuthSecSign uIdx stGhost) =
        (fgRoQueryAuthPure P P.isValidDhTriple b.q_total secrets stGhost >>=
          fun p => pure (p.1, clearAuthSecSign uIdx p.2)) := by
      unfold fgRoQueryAuthPure
      simp only [clearAuthSecSign_advRoLog, clearAuthSecSign_fgL, clearAuthSecSign_rawRoCache]
      cases parseRoSecrets secrets with
      | none => cases stGhost.rawRoCache.find? (fun (s, _) => s == secrets) <;> simp [clearAuthSecSign]
      | some _ => simp [clearAuthSecSign]
    rw [hRoClear, bind_assoc]
    rcases fgRoQueryAuthPure_eq_or_sample (hst := { base := tr.mst.hyb.base }) R hCache
      (secrets := secrets) with
      ⟨dk, hEval, hFg⟩ | ⟨newRaw, newFgL, hEval, hFg, hStep⟩
    · rw [hEval, hFg]; simp only [pure_bind]
      refine hCont (.drKeyResp dk) _ _ hDF ⟨{ stGhost with advRoLog := secrets :: stGhost.advRoLog },
        rfl, hBaseRel, hIdealEq, hSendEq, hRespEq, ⟨by dsimp; rw [hAdvEq.1], hAdvEq.2⟩,
        hCache, hRootCache, by dsimp; omega, by dsimp; omega, by dsimp [List.length_cons]; omega,
        by dsimp; omega, by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
        by simp [isAuthRecvQuery]; omega, validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks,
        hSess, hSigBudget, hLatchF⟩
    · rw [hEval, hFg]; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleDRKey96 _ _ (fun dk _ => ?_)
      rcases hStep dk (by omega) with ⟨hLenNew, hCacheNew⟩
      let stGhost' : FgAuthSimState S :=
        { stGhost with fgL := newFgL dk, rawRoCache := newRaw dk, advRoLog := secrets :: stGhost.advRoLog }
      refine hCont (.drKeyResp dk) _ _ hDF
        ⟨stGhost', rfl,
          ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
            hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
            hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hIdealEq, hSendEq, hRespEq, ⟨by dsimp [stGhost']; rw [hAdvEq.1], hAdvEq.2⟩,
          hCacheNew, hRootCache, by dsimp [stGhost']; omega, by dsimp [stGhost']; omega,
          by dsimp [List.length_cons]; omega, by dsimp; omega,
          by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
          by simp [isAuthRecvQuery]; omega, validAuthEcFg_of_fields_eq hValidEc,
          hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  | roRootQuery rk dh =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure
      AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind]
    rw [hSimEq]
    have hRootClear : fgRoRootQueryAuthPure P P.isValidDhTriple b.q_total rk dh
        (clearAuthSecSign uIdx stGhost) =
        (fgRoRootQueryAuthPure P P.isValidDhTriple b.q_total rk dh stGhost >>=
          fun p => pure (p.1, clearAuthSecSign uIdx p.2)) := by
      unfold fgRoRootQueryAuthPure; simp only [clearAuthSecSign_fgRootL, bind_assoc, pure_bind]; rfl
    rw [hRootClear, bind_assoc]
    rcases fgRoRootQueryAuthPure_eq_or_sample (hst := { base := tr.mst.hyb.base }) hP hvSk hRootCache
      (rk := rk) (dh := dh) with
      ⟨rk1, ck1_0, hEval, hFg⟩ | ⟨hEval, hFg, hStep⟩
    · rw [hEval, hFg]; simp only [pure_bind]
      refine hCont (.rootKdfResp rk1 ck1_0) _ _ hDF ⟨stGhost, rfl, hBaseRel, hIdealEq, hSendEq,
        hRespEq, hAdvEq, hCache, hRootCache, by omega, by omega, by dsimp; omega, by dsimp; omega,
        by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
        by simp [isAuthRecvQuery]; omega, validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks,
        hSess, hSigBudget, hLatchF⟩
    · rw [hEval, hFg]; simp only [bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun rk1 _ => ?_)
      refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun ck1_0 _ => ?_)
      have hRootNew := hStep rk1 ck1_0 (by omega)
      let stGhost' : FgAuthSimState S :=
        { stGhost with
          fgRootL := { rk := rk, dhPos := mkSecretPosPure P dh, rk1 := rk1, ck1_0 := ck1_0 } ::
            stGhost.fgRootL }
      refine hCont (.rootKdfResp rk1 ck1_0) _ _ hDF
        ⟨stGhost', rfl,
          ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
            hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
            hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hIdealEq, hSendEq, hRespEq, hAdvEq, hCache, hRootNew,
          by dsimp [stGhost']; omega, by dsimp [stGhost', List.length_cons]; omega,
          by dsimp; omega, by dsimp; omega,
          by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
          by simp [isAuthRecvQuery]; omega, validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks,
          hSess, hSigBudget, hLatchF⟩
  | revealDhSecrets =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG fgAuthM5RecvStepPure
      AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind]
    exact hUnch .noneResp
  | registerKey sk =>
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step pqxdhAuthImpl1KeyG registerAdvKey
      fgAuthM5RecvStepPure AuthDh3.fgAuthStepPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind]
    by_cases hLen : (sk.length != 32) = true
    · simp only [hLen, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch .noneResp
    · have hSkLen : sk.length = 32 := by simpa using hLen
      simp only [hLen, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind]
      let pk := P.x25519Base sk
      let stGhost' : FgAuthSimState S :=
        { stGhost with
          base := { stGhost.base with advKeys := (P.pow8 pk, pk) :: stGhost.base.advKeys }
          advKeyPows := (sk, P.pow8 pk) :: stGhost.advKeyPows }
      refine hCont (.pkResp pk) _ _ hDF ⟨stGhost', by rw [hSimEq]; rfl,
        ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq, hBaseRel.opkEntries_eq,
          hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq, hBaseRel.usedRecvOPK_eq,
          hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
        hIdealEq, hSendEq, hRespEq,
        ⟨hAdvEq.1, by simp [stGhost', hAdvEq.2.1, pk], fun kv hkv => by
          rcases List.mem_cons.mp hkv with rfl | hMem
          · exact ⟨hSkLen, rfl⟩
          · exact hAdvEq.2.2 kv hMem⟩,
        hCache, hRootCache, by dsimp [stGhost']; omega, by dsimp [stGhost']; omega,
        by dsimp; omega, by dsimp [List.length_cons]; omega,
        by simp [isAuthSendQuery]; omega, by simp [isAuthSendQuery]; omega,
        by simp [isAuthRecvQuery]; omega, validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks,
        hSess, hSigBudget, hLatchF⟩
  | _ => simp at hq

set_option maxHeartbeats 800000 in
private theorem fgAuthM5RecvStepCoupling_send (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (_hbLt : bIdx < S.N_spk_tot)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (_hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (_hDeadCont : ∀ r tr', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = true → 𝒟[k1 (r, tr')] {true} = 0)
    (_hHaltCont : ∀ r st', isTargetPrinCorrupted uIdx st'.sim = true →
      𝒟[k2 (r, st')] {true} =
        𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st') ==
          P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true})
    (hq : q matches .sendOPK .. ∨ q matches .sendNoOPK ..) :
    𝒟[authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvStepHaltPure P uSk P.isValidDhTriple uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q st >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache,
    hRootCache, hFgLen, hRootLen, hAdvRoLen, hAdvKeysLen, hSendLen, hIdealLen, hRespLen,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hLengths := validAuthEc_lengths_le_fg S P tr.mst.hyb.base hValidEc
  have hPrinEq := hBaseRel.principals_eq
  have hSpkEq := hBaseRel.spkBundles_eq
  have hFindHonClear := fgM5Recv_findHonClear (P := P) hSimEq hPrinEq hLengths.1
  unfold fgAuthM5RecvStepHaltPure
  simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  have hSendQ : isAuthSendQuery (.inr q) := by cases q <;> simp_all [isAuthSendQuery]
  have hSPos := hSendPos hSendQ
  have hRecvF : ¬ isAuthRecvQuery (.inr q) := by cases q <;> simp_all [isAuthRecvQuery]
  have hUnchSend : ∀ r, 𝒟[k1 (r, tr)] {true} ≤ 𝒟[k2 (r, st)] {true} := fun r =>
    hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hSendSub : ∀ (sid : SessionId S) (hIsSend : IsSendSessionId S sid)
      (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
      𝒟[authM5G4TraceSendStep S P sid u bundle m0 m1 tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvSendPure S P P.isValidDhTriple b.q_total sid u bundle m0 m1 st >>= k2] {true} := by
    intro sid hIsSend u bundle m0 m1
    have hUsedEq : st.sim.base.usedSendSessions = tr.mst.hyb.base.usedSendSessions := by
      rw [hSimEq, clearAuthSecSign_base_usedSendSessions, hBaseRel.usedSendSessions_eq]
    have hSecbEq : st.sim.base.secb = tr.mst.hyb.base.secb := by
      rw [hSimEq, clearAuthSecSign_base_secb, hBaseRel.secb_eq]
    have hPrinFind := fgM5Recv_prinFind hSimEq hPrinEq u.val
    have hKoskEq : koskBundleOkTake S P st.sim.base.principals st.sim.base.spkBundles
        st.sim.base.opkEntries st.sim.advKeyPows bundle =
        koskBundleOk P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
          tr.mst.hyb.base.opkEntries tr.mst.hyb.base.advKeys bundle := by
      rw [hSimEq, clearAuthSecSign_base_principals, clearAuthSecSign_base_spkBundles,
        clearAuthSecSign_base_opkEntries, clearAuthSecSign_advKeyPows,
        koskBundleOkTake_map_clearTargetPrinSecSign, hPrinEq, hSpkEq, hBaseRel.opkEntries_eq]
      simp only [erasePrincipalsOptFg, ↓reduceIte]
      exact koskBundleOkTake_erasePrin_eraseSpk_eq S P uIdx bIdx tr.mst.hyb.base.principals
        tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries stGhost.advKeyPows
        tr.mst.hyb.base.advKeys bundle hLengths.1 hLengths.2.1 hLengths.2.2.1 hAdvEq.2.1
    have hResSigEq : resolveSigPk P (st.sim.base.principals.take S.N_dh) bundle.ikB =
        resolveSigPk P tr.mst.hyb.base.principals bundle.ikB := by
      rw [hSimEq, clearAuthSecSign_base_principals, hPrinEq]
      simp only [erasePrincipalsOptFg, ↓reduceIte]
      rw [resolveSigPk_take_map_clearTargetPrinSecSign,
        List.take_of_length_le (by rw [erasePrincipalsFg_length]; exact hLengths.1),
        resolveSigPk_erasePrincipalsFg]
    have hProvEq : checkBundleProvenanceExact P (st.sim.base.principals.take S.N_dh)
        st.sim.base.spkBundles (st.sim.base.opkEntries.take S.N_dh) bundle =
        checkBundleProvenanceExact P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
          tr.mst.hyb.base.opkEntries bundle := by
      rw [hSimEq, clearAuthSecSign_base_principals, clearAuthSecSign_base_spkBundles,
        clearAuthSecSign_base_opkEntries, hPrinEq, hSpkEq, hBaseRel.opkEntries_eq]
      simp only [erasePrincipalsOptFg, ↓reduceIte]
      exact checkBundleProvenanceExact_erase_eq P uIdx bIdx tr.mst.hyb.base.principals
        tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries bundle hLengths.1 hLengths.2.2.1
    have hSpkIdealEq : checkBundleSpkHonIdeal P (st.sim.base.principals.take S.N_dh)
        (st.sim.base.spkBundles.take S.N_dh) bundle =
        checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle := by
      rw [hSimEq, clearAuthSecSign_base_principals, clearAuthSecSign_base_spkBundles, hPrinEq, hSpkEq]
      simp only [erasePrincipalsOptFg, ↓reduceIte]
      exact checkBundleSpkHonIdeal_erase_eq P uIdx bIdx tr.mst.hyb.base.principals
        tr.mst.hyb.base.spkBundles bundle hLengths.1 hLengths.2.1
    unfold authM5G4TraceSendStep fgAuthM5RecvSendPure
    simp only [hUsedEq, hSecbEq, hPrinFind, hFindHonClear, hKoskEq, hResSigEq, hProvEq,
      hSpkIdealEq, pure_bind]
    by_cases h1 : (m0.length != m1.length) = true
    · simp only [h1, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : tr.mst.hyb.base.usedSendSessions.contains sid = true
    · simp only [h2, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
    have h2F : tr.mst.hyb.base.usedSendSessions.contains sid = false := Bool.eq_false_iff.mpr h2
    simp only [h2F, Bool.false_eq_true, ↓reduceIte]
    cases hFU : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => dsimp only [Option.map]; simp only [pure_bind]; exact hUnchSend .noneResp
    | some pu =>
      rcases pu with ⟨u0, uEntry⟩
      rcases hPrins (u0, uEntry) (List.mem_of_find?_eq_some hFU) with ⟨huSkLen, huPk, _, huTgt⟩
      dsimp only
      cases hPeer : findHonestPrincipal P tr.mst.hyb.base.principals bundle.ikB <;> (
        first
        | (rename_i pp; rcases pp with ⟨_, pEntry⟩
           dsimp only [Option.map, Option.isSome_some]
           simp only [clearTargetPrinSecSign_corrupted, erasePrincipalEntryFg_corrupted]
           let isFresh : Bool := !pEntry.corrupted
           let isSome : Bool := true)
        | (dsimp only [Option.map, Option.isSome_none]
           let isFresh : Bool := false
           let isSome : Bool := false)
        by_cases h3 : (!isFresh && (m0 != m1)) = true
        · simp only [isFresh] at h3; simp only [h3, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
        simp only [isFresh] at h3; simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!koskBundleOk P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
            tr.mst.hyb.base.opkEntries tr.mst.hyb.base.advKeys bundle) = true
        · simp only [h4, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
        have hKoskT : koskBundleOk P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
            tr.mst.hyb.base.opkEntries tr.mst.hyb.base.advKeys bundle = true := by
          simpa using Bool.eq_false_iff.mpr h4
        have hSpkReg : (isGameSpk P tr.mst.hyb.base.spkBundles bundle.spkB ||
            isAdvRegistered P tr.mst.hyb.base.advKeys bundle.spkB) = true := by
          unfold koskBundleOk at hKoskT
          exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKoskT).1).2
        simp only [h4, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun ekASk hEk => ?_)
        have hEkLen := length_of_mem_support_sampleScalar32 hEk
        refine evalDist_bind_true_mono_of_support sampleCoins32 _ _ (fun kemCoins _ => ?_)
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun ephASk hEph => ?_)
        have hEphLen := length_of_mem_support_sampleScalar32 hEph
        refine evalDist_bind_true_mono_of_support sampleCoins32 _ _ (fun spqrCoins _ => ?_)
        by_cases h5 : (!(P.sigVerify (resolveSigPk P tr.mst.hyb.base.principals bundle.ikB)
            (encodeEC bundle.spkB) bundle.spkSig &&
          P.sigVerify (resolveSigPk P tr.mst.hyb.base.principals bundle.ikB)
            (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
        · simp only [h5, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
        simp only [h5, Bool.false_eq_true, ↓reduceIte]
        cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
        | none => simp only [pure_bind]; exact hUnchSend .noneResp
        | some sc =>
          rcases sc with ⟨ss, kemCt⟩
          rcases hProv1 : checkBundleProvenanceExact P tr.mst.hyb.base.principals
              tr.mst.hyb.base.spkBundles tr.mst.hyb.base.opkEntries bundle with ⟨spkHon, opkHon, pqspkHon⟩
          dsimp only
          simp only [clearTargetPrinSecSign_ikAPk, clearTargetPrinSecSign_secIKA0,
            erasePrincipalEntryFg_ikAPk]
          by_cases hId : (isFresh || (isSome &&
              checkBundleSpkHonIdeal P tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles bundle &&
              pqspkHon)) = true
          · simp only [isFresh, isSome] at hId
            first
            | (exfalso; simp at hId; done)
            | (simp only [hId, ↓reduceIte, bind_assoc]
               refine evalDist_bind_true_mono_of_support sampleDRKey96 _ _ (fun drKey _ => ?_)
               refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun rk1 _ => ?_)
               refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun ck1_0 _ => ?_)
               refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun mkSeed _ => ?_)
               refine evalDist_bind_true_mono_of_support sampleBytes32 _ _ (fun ck1_1 _ => ?_)
               cases hSp : P.spqrInitSend drKey.pqrKey spqrCoins with
               | none =>
                 simp only [pure_bind]
                 exact hCont .noneResp _ st hDF ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq,
                   hRespEq, hAdvEq, hCache, hRootCache, by omega, by omega, by dsimp; omega, by dsimp; omega,
                   by simp only [hSendQ, ↓reduceIte]; omega, by simp only [hSendQ, ↓reduceIte]; omega,
                   by simp only [hRecvF, ↓reduceIte, Nat.sub_zero]; omega,
                   validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
               | some sp =>
                 rcases sp with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
                 dsimp only; simp only [bind_assoc]
                 refine evalDist_bind_true_mono_of_support sampleMessageKeys80 _ _ (fun mk _ => ?_)
                 unfold finishAuthM5Send; dsimp only
                 simp only [Option.isSome_some, ↓reduceIte, pure_bind]
                 let sessEntry : AuthInitiatorEntry S := {
                   sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                   peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                   spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon,
                   ekASk := ekASk, ephASk := ephASk, fresh := isFresh,
                   challenged := isFresh && (m0 != m1) }
                 refine hCont _ _ _ hDF ⟨{ stGhost with base := { stGhost.base with
                     sessions := sessEntry :: stGhost.base.sessions
                     usedSendSessions := sid :: stGhost.base.usedSendSessions } },
                   by rw [hSimEq]; simp [clearAuthSecSign, clearAuthSecSignBase, hBaseRel.secb_eq,
                     hBaseRel.usedSendSessions_eq, sessEntry, isFresh]; cases bundle.opkB? <;> rfl,
                   ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
                     hBaseRel.opkEntries_eq,
                     by dsimp only; rw [hBaseRel.sessions_eq]; unfold eraseAuthSessionsOptFg eraseAuthSessionEntryOptFg; simp [sessEntry, isFresh],
                     by dsimp only; rw [hBaseRel.usedSendSessions_eq],
                     hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
                   by dsimp only; rw [hIdealEq]; simp; cases bundle.opkB? <;> rfl, hSendEq, hRespEq, hAdvEq, hCache, hRootCache,
                   by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
                   by simp only [hSendQ, ↓reduceIte]; omega,
                   by simp only [hSendQ, ↓reduceIte, List.length_cons]; omega,
                   by simp only [hRecvF, ↓reduceIte, Nat.sub_zero]; omega,
                   AuthDh3.validAuthEcFg_cons_session hValidEc hIsSend h2F rfl rfl rfl rfl rfl rfl,
                   hPrins, hSpks, hOpks,
                   fun s hs => by rcases List.mem_cons.mp hs with rfl | hM; exact ⟨hEkLen, hEphLen⟩; exact hSess s hM,
                   hSigBudget, hLatchF⟩)
          · have hIdF := Bool.eq_false_iff.mpr hId
            simp only [isFresh, isSome] at hIdF
            simp only [hIdF, Bool.false_eq_true, ↓reduceIte, bind_assoc]
            rw [hSimEq]
            dsimp only [clearAuthSecSign_base_spkBundles, clearAuthSecSign_advKeyPows,
              clearAuthSecSign_fgL, clearAuthSecSign_fgRootL]
            rw [hSpkEq]
            let spkSk := lookupSpkSkTake S P (eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles)
              stGhost.advKeyPows bundle.spkB
            have hPos1 : FgPosRightRep P vSk
                (computeTwoSideOrPairPosPure P (erasePrincipalEntryFg uIdx u0 uEntry).secIKA0 spkSk
                  uEntry.ikAPk bundle.spkB)
                (P.x25519 uEntry.secIKA0 bundle.spkB) :=
              computeTwoSideOrPairPosPure_erasePrin_lookupSpkSkTake_fgPosRightRep S P hP uIdx bIdx
                uSk vSk tr.mst.hyb.base.spkBundles stGhost.advKeyPows tr.mst.hyb.base.advKeys
                u0 uEntry bundle.spkB ⟨huSkLen, huPk, huTgt⟩ hSpks hLengths.2.1 hAdvEq.2.1
                hAdvEq.2.2 hSpkReg
            have hPos2 : FgPosRightRep P uSk
                (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.ikB)
                (P.x25519 ekASk bundle.ikB) := by
              rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] (P.x25519Base ekASk) bundle.ikB hEkLen]
              exact R.sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _)
            have hPos3 : FgPosRightRep P vSk
                (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.spkB)
                (P.x25519 ekASk bundle.spkB) := by
              rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] (P.x25519Base ekASk) bundle.spkB hEkLen]
              exact R.sec3 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _)
            have hPos4 : FgOptRightRep P vSk
                (computeOptPosPure P ekASk (P.x25519Base ekASk)
                  (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk))))
                (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) :=
              computeOptPosPure_left_len32_fgOptRightRep P hP.toWellFormedPrimitivesδ vSk ekASk
                (P.x25519Base ekASk) hEkLen bundle.opkB?
            have hPosR : FgRootPosRep P vSk (mkSecretPosPure P (P.x25519 ephASk bundle.spkB))
                (P.x25519 ephASk bundle.spkB) := fgRootPosRep_mkSecret P vSk _
            have hTup : FgTupleRel R
                (computeTwoSideOrPairPosPure P (erasePrincipalEntryFg uIdx u0 uEntry).secIKA0 spkSk
                  uEntry.ikAPk bundle.spkB)
                (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.ikB)
                (computeTwoSideOrPairPosPure P ekASk [] (P.x25519Base ekASk) bundle.spkB)
                (computeOptPosPure P ekASk (P.x25519Base ekASk)
                  (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk))))
                (P.x25519 uEntry.secIKA0 bundle.spkB) (P.x25519 ekASk bundle.ikB)
                (P.x25519 ekASk bundle.spkB)
                (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss :=
              ⟨hPos1, hPos2, hPos3, hPos4, (hP.toWellFormedPrimitivesδ.kemEncaps_len _ _ _ _ hEnc).1⟩
            refine AuthDh3.couple_fgPatch_and_fgRootPatch P hP R hvSk hCache hRootCache (by omega)
              (by omega) hTup hPosR _ _
              (fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hCache' hRootCache'
                  hFgLen' hRootLen' => ?_)
            dsimp only
            cases hSp : P.spqrInitSend drKey.pqrKey spqrCoins with
            | none =>
              simp only [pure_bind]
              refine hCont .noneResp _ _ hDF
                ⟨{ stGhost with fgL := fgL', fgRootL := fgRootL' },
                  by simp [clearAuthSecSign, clearAuthSecSignBase],
                  ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
                    hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
                    hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
                  hIdealEq, by dsimp only; rw [hSendEq], hRespEq, hAdvEq, hCache', hRootCache',
                  by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
                  by simp only [hSendQ, ↓reduceIte, List.length_cons]; omega,
                  by dsimp only; simp only [hSendQ, ↓reduceIte]; omega,
                  by simp only [hRecvF, ↓reduceIte, Nat.sub_zero]; omega,
                  validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget,
                  hLatchF⟩
            | some sp =>
              rcases sp with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩; dsimp only
              unfold finishAuthM5Send; dsimp only
              try simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              try simp only [Option.isSome_some, ↓reduceIte]
              simp only [pure_bind]
              let sessEntry : AuthInitiatorEntry S := {
                sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                spkHonest := spkHon, opkHonest := false, pqspkHonest := pqspkHon,
                ekASk := ekASk, ephASk := ephASk, fresh := isFresh,
                challenged := isFresh && (m0 != m1) }
              refine hCont _ _ _ hDF
                ⟨{ stGhost with
                    base := { stGhost.base with
                      sessions := sessEntry :: stGhost.base.sessions
                      usedSendSessions := sid :: stGhost.base.usedSendSessions }
                    fgL := fgL', fgRootL := fgRootL' },
                  by simp [clearAuthSecSign, clearAuthSecSignBase, hBaseRel.secb_eq, hSpkEq,
                    hBaseRel.usedSendSessions_eq, sessEntry, isFresh]; cases bundle.opkB? <;> rfl,
                  ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
                    hBaseRel.opkEntries_eq,
                    by dsimp only; rw [hBaseRel.sessions_eq]; unfold eraseAuthSessionsOptFg eraseAuthSessionEntryOptFg; simp [sessEntry, isFresh],
                    by dsimp only; rw [hBaseRel.usedSendSessions_eq],
                    hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
                  by dsimp only; (try simp only [Bool.false_eq_true, ↓reduceIte]); exact hIdealEq,
                  by dsimp only; rw [hSendEq], hRespEq, hAdvEq, hCache', hRootCache',
                  by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
                  by simp only [hSendQ, ↓reduceIte, List.length_cons]; omega,
                  by dsimp only; (try simp only [Bool.false_eq_true, ↓reduceIte]); simp only [hSendQ, ↓reduceIte]; omega,
                  by simp only [hRecvF, ↓reduceIte, Nat.sub_zero]; omega,
                  AuthDh3.validAuthEcFg_cons_session hValidEc hIsSend h2F rfl rfl rfl rfl rfl rfl,
                  hPrins, hSpks, hOpks,
                  fun s hs => by rcases List.mem_cons.mp hs with rfl | hM; exact ⟨hEkLen, hEphLen⟩; exact hSess s hM,
                  hSigBudget, hLatchF⟩)
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5G4TracePreStep authM5G4TraceStep fgAuthM5RecvStepPure
    by_cases hOpt : bundle.opkB?.isNone = true
    · simp only [hOpt, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact hSendSub (.sendOPK u i) trivial u bundle m0 m1
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5G4TracePreStep authM5G4TraceStep fgAuthM5RecvStepPure
    by_cases hOpt : bundle.opkB?.isSome = true
    · simp only [hOpt, ↓reduceIte, pure_bind]; exact hUnchSend .noneResp
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact hSendSub (.sendNoOPK u i) trivial u bundle m0 m1
  | _ => simp at hq

private theorem fgAuthM5RecvFinish_coupling (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st)
    (hRecvQ : isAuthRecvQuery (.inr q)) (hRPos : 0 < remR) (hSendF : ¬ isAuthSendQuery (.inr q))
    (k : Fin S.N_id) (j : Fin S.N_recv) (msg : PreKeyMsg)
    (k0 : ℕ) (kEntry : PrincipalEntry) (kb0 : ℕ × ℕ) (bEntry : SpkBundleEntry)
    (hkInv : kEntry.secIKA0.length = 32 ∧ kEntry.ikAPk = P.x25519Base kEntry.secIKA0 ∧
      ((k0 == uIdx) = true → kEntry.secIKA0 = uSk))
    (hbInv : bEntry.spkSk.length = 32 ∧ bEntry.spkPk = P.x25519Base bEntry.spkSk ∧
      ((spkBundleFlatIdxVal S kb0 == bIdx) = true → bEntry.spkSk = vSk))
    (hKosk : (!koskSenderOk P tr.mst.hyb.base.principals tr.mst.hyb.base.advKeys msg.hdr.ikAPk) ≠ true)
    (hEkOnC : P.isCanonical msg.hdr.ekAPk = true) (hEphOnC : P.isCanonical msg.ephAPk = true)
    (ss : Bytes) (hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt = some ss)
    (opkPk? : Option Bytes) (opkDh? : Option Bytes) (pos4? : Option FgPoS)
    (hPos4 : FgOptRightRep P vSk pos4? opkDh?)
    (rRec : AuthRespRecord)
    (updBase : AuthState S → AuthState S)
    (fin1 : AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hFinNone : ∀ roC rtC irc msc,
      let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
        { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
          pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
      fin1 (none, roC, rtC, irc, msc) = (.noneResp,
        { hyb := { tr.mst.hyb with
            base := { tr.mst.hyb.base with roCache := roC, rootRoCache := rtC }
            recvKemRecs := rKem :: tr.mst.hyb.recvKemRecs }
          idealRootCache := irc, mkSaltCache := msc }))
    (hAccept : ∀ drKey rk1 ck1_1 pt roC rtC irc msc fgL' fgRootL'
        (stGhost : FgAuthSimState S),
      st.sim = clearAuthSecSign uIdx stGhost →
      FgAuthBaseRel true uIdx bIdx stGhost.base tr.mst.hyb.base →
      stGhost.respRecs = tr.respRecs →
      FgAdvEq P stGhost.advRoLog tr.advRoLog stGhost.advKeyPows tr.mst.hyb.base.advKeys →
      FgCacheRel (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) b.q_total fgL' stGhost.rawRoCache roC →
      FgRootCacheRel P vSk b.q_total fgRootL' rtC →
      fgL'.length + remT ≤ b.q_total → fgRootL'.length + remT ≤ b.q_total →
      let resp2 := match findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk with
        | some _ => AuthResponse.recvHonestResp
        | none => .recvUnfreshResp drKey rk1 ck1_1 pt
      𝒟[k1 ((fin1 (some (drKey, rk1, ck1_1, pt), roC, rtC, irc, msc)).1,
          { tr with
            mst := (fin1 (some (drKey, rk1, ck1_1, pt), roC, rtC, irc, msc)).2
            respRecs := rRec :: tr.respRecs })] {true} ≤
      𝒟[k2 (resp2, { st with sim := { st.sim with
          base := updBase st.sim.base, fgL := fgL', fgRootL := fgRootL',
          respRecs := rRec :: st.sim.respRecs } })] {true}) :
    let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
      { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
        pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
    let hstDec : AuthHybridState S :=
      { tr.mst.hyb with recvKemRecs := rKem :: tr.mst.hyb.recvKemRecs }
    let kEntrySim := clearTargetPrinSecSign uIdx k0 (erasePrincipalEntryFg uIdx k0 kEntry)
    let bEntrySim := eraseSpkBundleEntryFg S bIdx kb0 bEntry
    𝒟[evalAuthM5RecvSchedule .g4_fn P { tr.mst with hyb := hstDec } kEntry bEntry opkPk?
          (buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
            (P.x25519 bEntry.spkSk msg.hdr.ekAPk) opkDh? ss)
          msg >>= fun schedRes =>
        k1 ((fin1 schedRes).1, { tr with mst := (fin1 schedRes).2, respRecs := rRec :: tr.respRecs })] {true} ≤
    𝒟[fgAuthM5RecvFinishPure S P P.isValidDhTriple b.q_total msg kEntrySim bEntrySim opkPk? ss
          pos4? updBase { st with sim := { st.sim with respRecs := rRec :: st.sim.respRecs } } >>= k2] {true} := by
  let R := FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache,
    hRootCache, hFgLen, hRootLen, hAdvRoLen, hAdvKeysLen, hSendLen, hIdealLen, hRespLen,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hLengths := validAuthEc_lengths_le_fg S P tr.mst.hyb.base hValidEc
  have hFindHonClear := fgM5Recv_findHonClear (P := P) hSimEq hBaseRel.principals_eq hLengths.1
  have hTakeId : st.idealSessions.take S.N_send_tot = tr.mst.hyb.idealSessions := by
    rw [hIdealEq]; exact List.take_of_length_le (by omega)
  have hRejectWith : ∀ roC rtC irc msc fgL' fgRootL',
      FgCacheRel R b.q_total fgL' stGhost.rawRoCache roC →
      FgRootCacheRel P vSk b.q_total fgRootL' rtC →
      fgL'.length + remT ≤ b.q_total → fgRootL'.length + remT ≤ b.q_total →
      𝒟[k1 ((fin1 (none, roC, rtC, irc, msc)).1,
          { tr with
            mst := (fin1 (none, roC, rtC, irc, msc)).2,
            respRecs := rRec :: tr.respRecs })] {true} ≤
      𝒟[k2 (.noneResp, { st with sim := { st.sim with
          fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: st.sim.respRecs } })] {true} := by
    intro roC rtC irc msc fgL' fgRootL' hC' hRC' hFL' hRL'
    rw [hFinNone]; dsimp only
    exact hCont .noneResp _ _ hDF
      ⟨{ stGhost with fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: stGhost.respRecs },
        by rw [hSimEq]; rfl,
        ⟨hBaseRel.secb_eq, hBaseRel.principals_eq, hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
        hIdealEq, hSendEq, by dsimp; rw [hRespEq], hAdvEq, hC', hRC',
        by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
        by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
        by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
        by simp only [hRecvQ, ↓reduceIte, List.length_cons]; omega,
        validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hFgEq : st.sim.fgL = stGhost.fgL := by rw [hSimEq]; rfl
  have hFgRootEq : st.sim.fgRootL = stGhost.fgRootL := by rw [hSimEq]; rfl
  dsimp only
  unfold evalAuthM5RecvSchedule fgAuthM5RecvFinishPure
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone]
  simp only [clearTargetPrinSecSign_ikAPk, clearTargetPrinSecSign_secIKA0,
    erasePrincipalEntryFg_ikAPk, eraseSpkBundleEntryFg_spkPk,
    eraseSpkBundleEntryFg_pqspkPk, hTakeId, pure_bind]
  cases hMatch : tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    by_cases hSame : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · have hNeEph : (P.pow8 msg.ephAPk != P.pow8 s.ephAPk) = false := by simp [bne, hSame]
      simp only [hSame, hNeEph, ↓reduceIte, Bool.false_eq_true]
      cases hSp : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        simp only [pure_bind]
        simpa [hFgEq, hFgRootEq] using hRejectWith tr.mst.hyb.base.roCache tr.mst.hyb.base.rootRoCache
          tr.mst.idealRootCache tr.mst.mkSaltCache stGhost.fgL stGhost.fgRootL hCache hRootCache
          (by omega) (by omega)
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        by_cases hRepM : (sameSaltKey spqrSalt? s.spqrSalt? &&
            firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
            msg.aeadCt == s.aeadCt) = true
        · simp only [hRepM, ↓reduceIte, pure_bind, hFindHonClear]
          have hAcc := hAccept s.drKey s.rk1 s.ck1_1 s.msgPlain tr.mst.hyb.base.roCache
            tr.mst.hyb.base.rootRoCache tr.mst.idealRootCache tr.mst.mkSaltCache
            stGhost.fgL stGhost.fgRootL stGhost hSimEq hBaseRel hRespEq hAdvEq hCache hRootCache
            (by omega) (by omega)
          cases hSendP : findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk with
          | none => simpa [hSendP, hFgEq, hFgRootEq] using hAcc
          | some spH => simpa [hSendP, hFgEq, hFgRootEq] using hAcc
        · simp only [hRepM, Bool.false_eq_true, ↓reduceIte, pure_bind]
          simpa [hFgEq, hFgRootEq] using hRejectWith tr.mst.hyb.base.roCache tr.mst.hyb.base.rootRoCache
            tr.mst.idealRootCache tr.mst.mkSaltCache stGhost.fgL stGhost.fgRootL hCache hRootCache
            (by omega) (by omega)
    · have hNeEph : (P.pow8 msg.ephAPk != P.pow8 s.ephAPk) = true := by
        simp [bne, Bool.eq_false_iff.mpr hSame]
      simp only [Bool.eq_false_iff.mpr hSame, hNeEph, Bool.false_eq_true, ↓reduceIte,
        bind_assoc, pure_bind]
      refine evalDist_bind_true_le_of_support_const _ _ _ (fun ircRes _ => ?_)
      simpa [hFgEq, hFgRootEq] using hRejectWith tr.mst.hyb.base.roCache tr.mst.hyb.base.rootRoCache
        ircRes.2 tr.mst.mkSaltCache stGhost.fgL stGhost.fgRootL hCache hRootCache
        (by omega) (by omega)
  | none =>
    dsimp only; simp only [bind_assoc]
    have hIkOnC : onCurveKeyLocal P msg.hdr.ikAPk :=
      onCurveKeyLocal_of_koskSenderOk P tr.mst.hyb.base.principals
        tr.mst.hyb.base.advKeys msg.hdr.ikAPk
        (fun kv hkv => ⟨(hPrins kv hkv).1, (hPrins kv hkv).2.1⟩) hAdvEq.2.2 hKosk
    have hPos1 : FgPosRightRep P vSk (computeTwoSideOrPairPosPure P []
        (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ikAPk bEntry.spkPk)
        (P.x25519 bEntry.spkSk msg.hdr.ikAPk) :=
      computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry
        msg.hdr.ikAPk hbInv hIkOnC
    have hPos2 : FgPosRightRep P uSk (computeTwoSideOrPairPosPure P []
        (erasePrincipalEntryFg uIdx k0 kEntry).secIKA0 msg.hdr.ekAPk kEntry.ikAPk)
        (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) :=
      computeTwoSideOrPairPosPure_erasePrin_fgPosRightRep P hP uIdx uSk k0 kEntry
        msg.hdr.ekAPk hkInv (Or.inl hEkOnC)
    have hPos3 : FgPosRightRep P vSk (computeTwoSideOrPairPosPure P []
        (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ekAPk bEntry.spkPk)
        (P.x25519 bEntry.spkSk msg.hdr.ekAPk) :=
      computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry
        msg.hdr.ekAPk hbInv (Or.inl hEkOnC)
    have hPosR : FgRootPosRep P vSk (computeTwoSideOrPairPosPure P []
        (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.ephAPk bEntry.spkPk)
        (P.x25519 bEntry.spkSk msg.ephAPk) :=
      fgRootPosRep_of_fgPosRightRep
        (computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry
          msg.ephAPk hbInv (Or.inl hEphOnC))
    have hTup : FgTupleRel R
        (computeTwoSideOrPairPosPure P []
          (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ikAPk bEntry.spkPk)
        (computeTwoSideOrPairPosPure P []
          (erasePrincipalEntryFg uIdx k0 kEntry).secIKA0 msg.hdr.ekAPk kEntry.ikAPk)
        (computeTwoSideOrPairPosPure P []
          (eraseSpkBundleEntryFg S bIdx kb0 bEntry).spkSk msg.hdr.ekAPk bEntry.spkPk)
        pos4?
        (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
        (P.x25519 bEntry.spkSk msg.hdr.ekAPk) opkDh? ss :=
      ⟨hPos1, hPos2, hPos3, hPos4, hP.toWellFormedPrimitivesδ.kemDecaps_len _ _ _ hDec⟩
    rw [hFgEq, hFgRootEq]
    refine AuthDh3.couple_fgPatch_and_fgRootPatch P hP R hvSk hCache hRootCache (by omega)
      (by omega) hTup hPosR _ _
      (fun drKey rk1 ck1_0 roCache' rootRoCache' fgL' fgRootL' hCache' hRootCache'
          hFgLen' hRootLen' => ?_)
    dsimp only; rw [hFindHonClear]
    have hRejP := hRejectWith roCache' rootRoCache' tr.mst.idealRootCache tr.mst.mkSaltCache
      fgL' fgRootL' hCache' hRootCache' (by omega) (by omega)
    have hRest :
        𝒟[(match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
            | none => pure (none, roCache', rootRoCache', tr.mst.idealRootCache, tr.mst.mkSaltCache)
            | some (_, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none => pure (none, roCache', rootRoCache', tr.mst.idealRootCache, tr.mst.mkSaltCache)
              | some pt =>
                pure (some (drKey, rk1, P.chainKdfNext ck1_0, pt), roCache', rootRoCache',
                  tr.mst.idealRootCache, tr.mst.mkSaltCache)) >>= fun schedRes =>
          k1 ((fin1 schedRes).1, { tr with mst := (fin1 schedRes).2, respRecs := rRec :: tr.respRecs })] {true} ≤
        𝒟[(match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
            | none => pure (.noneResp, { st with sim := { st.sim with
                fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: st.sim.respRecs } })
            | some (_, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none => pure (.noneResp, { st with sim := { st.sim with
                  fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: st.sim.respRecs } })
              | some pt =>
                let resp2 := match findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk with
                  | some _ => AuthResponse.recvHonestResp
                  | none => .recvUnfreshResp drKey rk1 (P.chainKdfNext ck1_0) pt
                pure (resp2, { st with sim := { st.sim with
                  base := updBase st.sim.base, fgL := fgL', fgRootL := fgRootL',
                  respRecs := rRec :: st.sim.respRecs } })) >>= k2] {true} := by
      cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => simp only [pure_bind]; exact hRejP
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none => simp only [pure_bind]; exact hRejP
        | some pt =>
          simp only [pure_bind]
          exact hAccept drKey rk1 (P.chainKdfNext ck1_0) pt roCache' rootRoCache'
            tr.mst.idealRootCache tr.mst.mkSaltCache fgL' fgRootL' stGhost hSimEq hBaseRel
            hRespEq hAdvEq hCache' hRootCache' (by omega) (by omega)
    cases hF : findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none =>
      simp only [hF, Option.map_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
      exact hRest
    | some sp =>
      rcases sp with ⟨_, sEntry⟩
      cases hCor : sEntry.corrupted with
      | false =>
        simp only [hCor, Option.map_some, clearTargetPrinSecSign_corrupted, erasePrincipalEntryFg_corrupted,
          Bool.not_false, Bool.true_and, ↓reduceIte, pure_bind]
        exact hRejP
      | true =>
        simp only [hF, hCor, Option.map_some, clearTargetPrinSecSign_corrupted, erasePrincipalEntryFg_corrupted,
          Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hRest ⊢
        exact hRest

private theorem fgAuthM5RecvStepCoupling_recv (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (_hbLt : bIdx < S.N_spk_tot)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st)
    (_hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (_hDeadCont : ∀ r tr', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = true → 𝒟[k1 (r, tr')] {true} = 0)
    (_hHaltCont : ∀ r st', isTargetPrinCorrupted uIdx st'.sim = true →
      𝒟[k2 (r, st')] {true} =
        𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st') ==
          P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true})
    (hq : q matches .recvOPK .. ∨ q matches .recvNoOPK ..) :
    𝒟[authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvStepHaltPure P uSk P.isValidDhTriple uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q st >>= k2] {true} := by
  have hInv0 := hInv
  obtain ⟨_, hNotCorrSim⟩ := fgM5Recv_notCorrSim hDF hInv
  rcases hInv with ⟨stGhost, hSimEq, hBaseRel, hIdealEq, hSendEq, hRespEq, hAdvEq, hCache,
    hRootCache, hFgLen, hRootLen, hAdvRoLen, hAdvKeysLen, hSendLen, hIdealLen, hRespLen,
    hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hLengths := validAuthEc_lengths_le_fg S P tr.mst.hyb.base hValidEc
  have hPrinEq := hBaseRel.principals_eq
  have hSpkEq := hBaseRel.spkBundles_eq
  have hUnchResp : ∀ r (rRec : AuthRespRecord) (cond : Bool), isAuthRecvQuery (.inr q) →
      𝒟[k1 (r, { tr with respRecs := if cond then rRec :: tr.respRecs else tr.respRecs })] {true} ≤
      𝒟[k2 (r, { st with sim := { st.sim with respRecs := if cond then rRec :: st.sim.respRecs else st.sim.respRecs } })] {true} := by
    intro r rRec cond hRq
    have hPos := hRecvPos hRq
    have hSendF : ¬ isAuthSendQuery (.inr q) := by cases q <;> simp_all [isAuthRecvQuery, isAuthSendQuery]
    cases cond
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hCont r tr st hDF (fgM5Recv_inv_mono hInv0 (Nat.le_succ _) (Nat.sub_le _ _) (Nat.sub_le _ _))
    · simp only [↓reduceIte]
      exact hCont r { tr with respRecs := rRec :: tr.respRecs }
        { st with sim := { st.sim with respRecs := rRec :: st.sim.respRecs } } hDF
        ⟨{ stGhost with respRecs := rRec :: stGhost.respRecs },
          by rw [hSimEq]; rfl, hBaseRel, hIdealEq, hSendEq, by dsimp; rw [hRespEq], hAdvEq,
          hCache, hRootCache, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
          by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
          by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
          by simp only [hRq, ↓reduceIte, List.length_cons]; omega,
          hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
  have hKybEq : st.sim.base.seenKyberBaseKeys = tr.mst.hyb.base.seenKyberBaseKeys := by
    rw [hSimEq, clearAuthSecSign_base_seenKyberBaseKeys, hBaseRel.usedKyberTriples_eq]
  have hSpkFind : ∀ (k : Fin S.N_id) (j : Fin S.N_recv),
      st.sim.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) =
      (tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))).map
        (fun (idx, b) => (idx, eraseSpkBundleEntryFg S bIdx idx b)) := fun k j => by
    rw [hSimEq, clearAuthSecSign_base_spkBundles, hSpkEq, find?_idx_eraseSpkBundlesFg]
  have hKoskEq : ∀ pk, koskSenderOkTake S P st.sim.base.principals st.sim.advKeyPows pk =
      koskSenderOk P tr.mst.hyb.base.principals tr.mst.hyb.base.advKeys pk := fun pk => by
    rw [hSimEq, clearAuthSecSign_base_principals, clearAuthSecSign_advKeyPows,
      koskSenderOkTake_map_clearTargetPrinSecSign, hPrinEq]
    simp only [erasePrincipalsOptFg, ↓reduceIte]
    exact koskSenderOkTake_erasePrincipalsFg_eq S P uIdx tr.mst.hyb.base.principals
      stGhost.advKeyPows tr.mst.hyb.base.advKeys pk hLengths.1 hAdvEq.2.1
  unfold fgAuthM5RecvStepHaltPure
  simp only [hNotCorrSim, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | recvOPK k j o msg =>
    have hRecvQ : isAuthRecvQuery (.inr (.recvOPK k j o msg)) := trivial
    have hRPos := hRecvPos hRecvQ
    have hSendF : ¬ isAuthSendQuery (.inr (.recvOPK k j o msg)) := by simp [isAuthSendQuery]
    have hUsedEq : st.sim.base.usedRecvOPK = tr.mst.hyb.base.usedRecvOPK := by
      rw [hSimEq, clearAuthSecSign_base_usedRecvOPK, hBaseRel.usedRecvOPK_eq]
    have hOpkEq : st.sim.base.opkEntries = tr.mst.hyb.base.opkEntries := by
      rw [hSimEq, clearAuthSecSign_base_opkEntries, hBaseRel.opkEntries_eq]
    have hPrinFind := fgM5Recv_prinFind hSimEq hPrinEq k.val
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step fgAuthM5RecvStepPure fgAuthM5RecvOPKPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hUsedEq, hKybEq, hOpkEq, hPrinFind,
      hSpkFind k j, hKoskEq msg.hdr.ikAPk, bind_assoc, pure_bind]
    by_cases hHdr : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [hHdr, ↓reduceIte, pure_bind]
      exact hUnchResp .noneResp rRec (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) hRecvQ
    have hHdrT : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == some (UInt32.ofNat o.val) && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by
      simpa using Bool.eq_false_iff.mpr hHdr
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdrT
    simp only [hHdr]
    simp only [hHdrT.1.1.2, hHdrT.1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    by_cases hUsed : tr.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val) = true
    · simp only [hUsed, ↓reduceIte]; simpa using hUnchResp .noneResp rRec true hRecvQ
    simp only [hUsed, Bool.false_eq_true, ↓reduceIte]
    by_cases hKosk : (!koskSenderOk P tr.mst.hyb.base.principals tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [hKosk, ↓reduceIte, pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
    simp only [hKosk, Bool.false_eq_true, ↓reduceIte]
    cases hFK : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [Option.map_none, pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
    | some pk =>
      rcases pk with ⟨k0, kEntry⟩; dsimp only [Option.map]
      rcases hPrins (k0, kEntry) (List.mem_of_find?_eq_some hFK) with ⟨hkSkLen, hkPk, _, hkTgt⟩
      cases hFB : tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
      | some pb =>
        rcases pb with ⟨kb0, bEntry⟩; dsimp only [Option.map]
        rcases hSpks (kb0, bEntry) (List.mem_of_find?_eq_some hFB) with ⟨hbSkLen, hbPk, hbTgt⟩
        cases hFO : tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => simp only [pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
        | some po =>
          rcases po with ⟨ko0, oEntry⟩; dsimp only
          rcases hOpks (ko0, oEntry) (List.mem_of_find?_eq_some hFO) with ⟨hoSkLen, hoPk⟩
          by_cases hCons : oEntry.consumed = true
          · simp only [hCons, ↓reduceIte, pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
          simp only [hCons, Bool.false_eq_true, ↓reduceIte, eraseSpkBundleEntryFg_pqspkSk]
          by_cases hRep : (!(checkAndMarkKyberBaseKeySeen tr.mst.hyb.base.seenKyberBaseKeys k.val
              msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
              !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
          · simp only [hRep, ↓reduceIte, pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
          have hRepF := Bool.eq_false_iff.mpr hRep
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hRepF
          simp only [hRep, Bool.false_eq_true, ↓reduceIte]
          cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
          | none => simp only [pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
          | some ss =>
            have hValidOpk' : ValidOpkEntries S (tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))) :=
              (validOpkEntries_map_consumed S P (k.val, j.val, o.val) tr.mst.hyb.base.opkEntries
                hValidEc.2.2.1).1
            have hOpks' : ∀ kv ∈ tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
                kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk := by
              intro kv hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heM, hEq⟩
              have hO := hOpks (idx, e) heM
              by_cases h1 : idx == (k.val, j.val, o.val) <;>
                simp only [h1, ↓reduceIte, Bool.false_eq_true] at hEq <;> (subst hEq; exact hO)
            have hPos4 : FgOptRightRep P vSk
                (some (computeTwoSideOrPairPosPure P [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk))
                (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk)) := by
              dsimp only [FgOptRightRep]
              rw [computeTwoSideOrPairPosPure_nil_right_len32 P oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk hoSkLen]
              exact ⟨hP.toWellFormedPrimitivesδ.x25519_len _ _, Or.inl rfl⟩
            let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
              { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
                pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
            dsimp only; simp only [bind_assoc, pure_bind]
            refine fgAuthM5RecvFinish_coupling S b P hP uIdx bIdx uSk vSk huSk hvSk
              (.recvOPK k j o msg) remT remS remR tr st hDF hInv0 hRecvQ hRPos hSendF k j msg
              k0 kEntry kb0 bEntry ⟨hkSkLen, hkPk, hkTgt⟩ ⟨hbSkLen, hbPk, hbTgt⟩ hKosk
              hRepF.1.2 hRepF.2 ss hDec (some oEntry.opkPk) (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk))
              (some (computeTwoSideOrPairPosPure P [] oEntry.opkSk msg.hdr.ekAPk oEntry.opkPk)) hPos4
              rRec _ _ k1 k2 hCont ?_ ?_
            · intro _ _ _ _; rfl
            intro drKey rk1 ck1_1 pt roC rtC irc msc fgL' fgRootL' stG hSE hBR hRE hAE hC' hRC' hFL' hRL'
            have hStepInv : ∀ (won : Bool) (sEv : List SentOPKEvent) (ev : List RecvdOPKEvent),
                FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
                  (remS - if isAuthSendQuery (.inr (.recvOPK k j o msg)) then 1 else 0)
                  (remR - if isAuthRecvQuery (.inr (.recvOPK k j o msg)) then 1 else 0)
                  { tr with
                    mst :=
                      { hyb := { tr.mst.hyb with
                          base := { tr.mst.hyb.base with
                            hasWonAuth := won
                            opkEntries := tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                              if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                            usedRecvOPK := (k.val, j.val, o.val) :: tr.mst.hyb.base.usedRecvOPK
                            seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen
                              tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
                            sentOPKEvents := sEv
                            recvdOPKEvents := ev
                            roCache := roC, rootRoCache := rtC }
                          recvKemRecs := rKem :: tr.mst.hyb.recvKemRecs }
                        idealRootCache := irc, mkSaltCache := msc }
                    respRecs := rRec :: tr.respRecs }
                  { st with sim := { st.sim with
                      base := { st.sim.base with
                        opkEntries := tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                        usedRecvOPK := (k.val, j.val, o.val) :: st.sim.base.usedRecvOPK
                        seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen
                          tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 }
                      fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: st.sim.respRecs } } := fun _ _ _ =>
              ⟨{ stG with
                  base := { stG.base with
                    opkEntries := tr.mst.hyb.base.opkEntries.map (fun (idx, e) =>
                      if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
                    usedRecvOPK := (k.val, j.val, o.val) :: stG.base.usedRecvOPK
                    seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen
                      tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 }
                  fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: stG.respRecs },
                by rw [hSE]; simp [rRec, clearAuthSecSign, clearAuthSecSignBase, hBR.opkEntries_eq,
                  hBR.usedRecvOPK_eq],
                ⟨hBR.secb_eq, hBR.principals_eq, hBR.spkBundles_eq, rfl, hBR.sessions_eq,
                  hBR.usedSendSessions_eq, by dsimp; rw [hBR.usedRecvOPK_eq], hBR.usedRecvNoOPK_eq, rfl⟩,
                hIdealEq, hSendEq, by dsimp; rw [hRE], hAE, hC', hRC',
                by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
                by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
                by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
                by simp only [hRecvQ, ↓reduceIte, List.length_cons]; omega,
                ⟨hValidEc.1, hValidEc.2.1, hValidOpk', hValidEc.2.2.2⟩,
                hPrins, hSpks, hOpks', hSess, hSigBudget, hLatchF⟩
            unfold finishAuthM5RecvOPK; dsimp only
            cases findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk with
            | none => exact hCont _ _ _ hDF (hStepInv _ _ _)
            | some spH =>
              rcases spH with ⟨_, sEntry⟩
              cases hCor : sEntry.corrupted with
              | false => simp only [hCor, Bool.not_false, ↓reduceIte]; refine hCont _ _ _ ?_ (hStepInv _ _ _); exact hDF
              | true =>
                simp only [hCor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                refine hCont _ _ _ ?_ (hStepInv _ _ _)
                exact hDF
  | recvNoOPK k j l msg =>
    have hRecvQ : isAuthRecvQuery (.inr (.recvNoOPK k j l msg)) := trivial
    have hRPos := hRecvPos hRecvQ
    have hSendF : ¬ isAuthSendQuery (.inr (.recvNoOPK k j l msg)) := by simp [isAuthSendQuery]
    have hUsedEq : st.sim.base.usedRecvNoOPK = tr.mst.hyb.base.usedRecvNoOPK := by
      rw [hSimEq, clearAuthSecSign_base_usedRecvNoOPK, hBaseRel.usedRecvNoOPK_eq]
    have hPrinFind := fgM5Recv_prinFind hSimEq hPrinEq k.val
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    unfold authM5G4TracePreStep authM5G4TraceStep authM5Step fgAuthM5RecvStepPure fgAuthM5RecvNoOPKPure
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hUsedEq, hKybEq, hPrinFind,
      hSpkFind k j, hKoskEq msg.hdr.ikAPk, bind_assoc, pure_bind]
    by_cases hHdr : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
    · simp only [hHdr, ↓reduceIte, pure_bind]
      exact hUnchResp .noneResp rRec (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) hRecvQ
    have hHdrT : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
        msg.hdr.opkId? == none && msg.hdr.ikAPk.length == 32 &&
        msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by
      simpa using Bool.eq_false_iff.mpr hHdr
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdrT
    simp only [hHdr]
    simp only [hHdrT.1.1.2, hHdrT.1.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    by_cases hUsed : tr.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val) = true
    · simp only [hUsed, ↓reduceIte]; simpa using hUnchResp .noneResp rRec true hRecvQ
    simp only [hUsed, Bool.false_eq_true, ↓reduceIte]
    by_cases hKosk : (!koskSenderOk P tr.mst.hyb.base.principals tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
    · simp only [hKosk, ↓reduceIte, pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
    simp only [hKosk, Bool.false_eq_true, ↓reduceIte]
    cases hFK : tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp only [Option.map_none, pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
    | some pk =>
      rcases pk with ⟨k0, kEntry⟩; dsimp only [Option.map]
      rcases hPrins (k0, kEntry) (List.mem_of_find?_eq_some hFK) with ⟨hkSkLen, hkPk, _, hkTgt⟩
      cases hFB : tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp only [pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
      | some pb =>
        rcases pb with ⟨kb0, bEntry⟩; dsimp only [Option.map]
        rcases hSpks (kb0, bEntry) (List.mem_of_find?_eq_some hFB) with ⟨hbSkLen, hbPk, hbTgt⟩
        simp only [eraseSpkBundleEntryFg_pqspkSk]
        by_cases hRep : (!(checkAndMarkKyberBaseKeySeen tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · simp only [hRep, ↓reduceIte, pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
        have hRepF := Bool.eq_false_iff.mpr hRep
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hRepF
        simp only [hRep, Bool.false_eq_true, ↓reduceIte]
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => simp only [pure_bind]; simpa using hUnchResp .noneResp rRec true hRecvQ
        | some ss =>
          let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
              pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
          dsimp only; simp only [bind_assoc, pure_bind]
          refine fgAuthM5RecvFinish_coupling S b P hP uIdx bIdx uSk vSk huSk hvSk
            (.recvNoOPK k j l msg) remT remS remR tr st hDF hInv0 hRecvQ hRPos hSendF k j msg
            k0 kEntry kb0 bEntry ⟨hkSkLen, hkPk, hkTgt⟩ ⟨hbSkLen, hbPk, hbTgt⟩ hKosk
            hRepF.1.2 hRepF.2 ss hDec none none none trivial
            rRec _ _ k1 k2 hCont ?_ ?_
          · intro _ _ _ _; rfl
          intro drKey rk1 ck1_1 pt roC rtC irc msc fgL' fgRootL' stG hSE hBR hRE hAE hC' hRC' hFL' hRL'
          have hStepInv : ∀ (won : Bool) (sEv : List SentNoOPKEvent) (ev : List RecvdNoOPKEvent),
              FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
                (remS - if isAuthSendQuery (.inr (.recvNoOPK k j l msg)) then 1 else 0)
                (remR - if isAuthRecvQuery (.inr (.recvNoOPK k j l msg)) then 1 else 0)
                { tr with
                  mst :=
                    { hyb := { tr.mst.hyb with
                        base := { tr.mst.hyb.base with
                          hasWonAuth := won
                          usedRecvNoOPK := (k.val, j.val, l.val) :: tr.mst.hyb.base.usedRecvNoOPK
                          seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen
                            tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
                          sentNoOPKEvents := sEv
                          recvdNoOPKEvents := ev
                          roCache := roC, rootRoCache := rtC }
                        recvKemRecs := rKem :: tr.mst.hyb.recvKemRecs }
                      idealRootCache := irc, mkSaltCache := msc }
                  respRecs := rRec :: tr.respRecs }
                { st with sim := { st.sim with
                    base := { st.sim.base with
                      usedRecvNoOPK := (k.val, j.val, l.val) :: st.sim.base.usedRecvNoOPK
                      seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen
                        tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 }
                    fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: st.sim.respRecs } } := fun _ _ _ =>
            ⟨{ stG with
                base := { stG.base with
                  usedRecvNoOPK := (k.val, j.val, l.val) :: stG.base.usedRecvNoOPK
                  seenKyberBaseKeys := (checkAndMarkKyberBaseKeySeen
                    tr.mst.hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 }
                fgL := fgL', fgRootL := fgRootL', respRecs := rRec :: stG.respRecs },
              by rw [hSE]; simp [rRec, clearAuthSecSign, clearAuthSecSignBase, hBR.usedRecvNoOPK_eq],
              ⟨hBR.secb_eq, hBR.principals_eq, hBR.spkBundles_eq, hBR.opkEntries_eq, hBR.sessions_eq,
                hBR.usedSendSessions_eq, hBR.usedRecvOPK_eq, by dsimp; rw [hBR.usedRecvNoOPK_eq], rfl⟩,
              hIdealEq, hSendEq, by dsimp; rw [hRE], hAE, hC', hRC',
              by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
              by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
              by simp only [hSendF, ↓reduceIte, Nat.sub_zero]; omega,
              by simp only [hRecvQ, ↓reduceIte, List.length_cons]; omega,
              validAuthEcFg_of_fields_eq hValidEc, hPrins, hSpks, hOpks, hSess, hSigBudget, hLatchF⟩
          unfold finishAuthM5RecvNoOPK; dsimp only
          cases findHonestPrincipal P tr.mst.hyb.base.principals msg.hdr.ikAPk with
          | none => exact hCont _ _ _ hDF (hStepInv _ _ _)
          | some spH =>
            rcases spH with ⟨_, sEntry⟩
            cases hCor : sEntry.corrupted with
            | false => simp only [hCor, Bool.not_false, ↓reduceIte]; refine hCont _ _ _ ?_ (hStepInv _ _ _); exact hDF
            | true =>
              simp only [hCor, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine hCont _ _ _ ?_ (hStepInv _ _ _)
              exact hDF
  | _ => simp at hq

private theorem fgAuthM5RecvStepCoupling (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ) (hbLt : bIdx < S.N_spk_tot)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (remT remS remR : ℕ)
    (tr : AuthM5G4TraceState S) (st : FgAuthM5RecvSimState S)
    (hDF : deadAndUnlatchedM5Dh1 uIdx bIdx tr = false)
    (hInv : FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk (remT + 1) remS remR tr st)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (k1 : AuthResponse × AuthM5G4TraceState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthM5RecvSimState S → ProbComp Bool)
    (hCont : ∀ r tr' st', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = false →
      FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huSk hvSk remT
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) tr' st' →
      𝒟[k1 (r, tr')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r tr', deadAndUnlatchedM5Dh1 uIdx bIdx tr' = true → 𝒟[k1 (r, tr')] {true} = 0)
    (hHaltCont : ∀ r st', isTargetPrinCorrupted uIdx st'.sim = true →
      𝒟[k2 (r, st')] {true} =
        𝒟[(pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st') ==
          P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true}) :
    𝒟[authM5G4TracePreStep uIdx bIdx (some uSk) (some vSk) S P q tr >>= k1] {true} ≤
      𝒟[fgAuthM5RecvStepHaltPure P uSk P.isValidDhTriple uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q st >>= k2] {true} := by
  cases q with
  | initPrin _ =>
    exact fgAuthM5RecvStepCoupling_prin S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inl rfl)
  | corruptIK _ =>
    exact fgAuthM5RecvStepCoupling_prin S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inr rfl)
  | genSPK _ _ =>
    exact fgAuthM5RecvStepCoupling_genSPK S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont rfl
  | genOPK _ _ _ =>
    exact fgAuthM5RecvStepCoupling_simple S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inl rfl)
  | roQuery _ =>
    exact fgAuthM5RecvStepCoupling_simple S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inr (Or.inl rfl))
  | roRootQuery _ _ =>
    exact fgAuthM5RecvStepCoupling_simple S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inr (Or.inr (Or.inl rfl)))
  | revealDhSecrets =>
    exact fgAuthM5RecvStepCoupling_simple S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | registerKey _ =>
    exact fgAuthM5RecvStepCoupling_simple S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  | sendOPK _ _ _ _ _ =>
    exact fgAuthM5RecvStepCoupling_send S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inl rfl)
  | sendNoOPK _ _ _ _ _ =>
    exact fgAuthM5RecvStepCoupling_send S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inr rfl)
  | recvOPK _ _ _ _ =>
    exact fgAuthM5RecvStepCoupling_recv S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inl rfl)
  | recvNoOPK _ _ _ _ =>
    exact fgAuthM5RecvStepCoupling_recv S b P hP uIdx bIdx hbLt uSk vSk huSk hvSk _ remT remS remR
      tr st hDF hInv hSendPos hRecvPos k1 k2 hCont hDeadCont hHaltCont (Or.inr rfl)

/-! ## Top-level Case-A (`DH1`) `GapDhWithSign` bound on `runAuthM5G4Trace` -/

theorem prob_badAuthM5Dh1LatchedAt_le_gapDhWithSign (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b)
    (uIdx : ℕ) (_huIdx : uIdx ∈ Finset.range S.N_id)
    (bIdx : ℕ) (hbIdx : bIdx ∈ Finset.range S.N_spk_tot) :
    (𝒟[runAuthM5G4Trace S P A.1 >>= fun x =>
        pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2.2)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdvAt uIdx bIdx S b A) := by
  have hbLt : bIdx < S.N_spk_tot := Finset.mem_range.mp hbIdx
  unfold GapDhWithSignReal GapDhWithSign
  refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
  rw [← evalDist_runAuthM5G4Trace_eq_preSample uIdx bIdx P A.1
      (fun x => pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2.2)),
    gapDhWithSignExp_fgAuth1KeyGapDhRecvAdvAt_eq]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun uSk huSk => ?_)
  have huLen := length_of_mem_support_sampleScalar32 huSk
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun vSk hvSk => ?_)
  have hvLen := length_of_mem_support_sampleScalar32 hvSk
  refine evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  let obs2 : FgAuthM5RecvSimState S → ProbComp Bool := fun s2 =>
    pure (P.pow8 (pureExtractCdhFromAuthM5Recv S P P.isValidDhTriple b.q_total
      (P.x25519Base uSk) (P.x25519Base vSk) s2) == P.pow8 (P.x25519 uSk (P.x25519Base vSk)))
  exact evalDist_simulateQ_le_of_step_or_dead_or_halt_3
    (deadAndUnlatchedM5Dh1 uIdx bIdx)
    (fun s2 : FgAuthM5RecvSimState S => isTargetPrinCorrupted uIdx s2.sim)
    (FgAuthM5RecvSimInv S b P hP uIdx bIdx uSk vSk huLen hvLen)
    (pqxdhAuthM5G4TracePreImpl uIdx bIdx (some uSk) (some vSk) S P)
    (fgAuthM5RecvSimImpl P uSk P.isValidDhTriple uIdx bIdx S b.q_total
      (P.x25519Base uSk) (P.x25519Base vSk))
    (fun x => pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2)) obs2
    (fun q s1 hD x hx => deadAndUnlatchedM5Dh1_preserves P uIdx bIdx uSk vSk q s1 hD x hx)
    (fun oa s2 hC => evalDist_simulateQ_fgAuthM5RecvSimImpl_halted P uSk P.isValidDhTriple uIdx
      bIdx b.q_total (P.x25519Base uSk) (P.x25519Base vSk) oa obs2 s2 hC)
    (fun q remT remS remR s1 s2 hDF hInv hSP hRP k1 k2 hCont hDC hHC =>
      fgAuthM5RecvStepCoupling S b P hP uIdx bIdx hbLt uSk vSk huLen hvLen q remT remS remR s1 s2
        hDF hInv hSP hRP k1 k2 hCont hDC hHC)
    (fun _ s1 hD => by simp [badAuthM5Dh1LatchedAt_eq_false_of_dead P b.q_total uIdx bIdx s1 hD])
    (fun _ remT remS remR s1 s2 _ hInv =>
      fgAuthM5RecvSimInv_terminal_le S b P hP uIdx bIdx uSk vSk huLen hvLen remT remS remR s1 s2 hInv)
    A.1.run b.q_total S.N_send_tot S.N_recv_tot
    A.2.2.2.2.2.1 A.2.2.1 A.2.2.2.1
    (AuthM5G4TraceState.empty S secb) (FgAuthM5RecvSimState.empty S secb)
    (fgAuthM5RecvSimInv_empty S b P hP uIdx bIdx uSk vSk huLen hvLen secb)

/-- Top-level Case-A (`DH1`) `GapDhWithSign` bound on `runAuthM5G4Trace`. -/
theorem prob_badAuthM5Dh1Latched_le_gapDhWithSign (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5G4Trace S P A.1 >>= fun x =>
        pure (badAuthM5Dh1Latched P b.q_total x.2.2)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
  have hUnion := prob_badAuthM5Dh1Latched_le_sum P b.q_total (runAuthM5G4Trace S P A.1)
    (fun x => x.2.2)
  have hSum :
      (∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[runAuthM5G4Trace S P A.1 >>= fun x =>
          pure (badAuthM5Dh1LatchedAt P b.q_total uIdx bIdx x.2.2)] {true}).toReal) ≤
      ∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdvAt uIdx bIdx S b A) :=
    Finset.sum_le_sum (fun uIdx hu => Finset.sum_le_sum (fun bIdx hb =>
      prob_badAuthM5Dh1LatchedAt_le_gapDhWithSign S b P hP A uIdx hu bIdx hb))
  rw [sum_gapDhWithSign_fgAuth1KeyGapDhRecvAdv_eq S P P.isValidDhTriple P.pow8 b A] at hSum
  exact hUnion.trans hSum

end Proofs.SignalPqxdh.Security
