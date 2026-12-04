/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import Computational.Proofs.Hndl.Pqxdh.SamplingBase
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import Computational.Proofs.Hndl.Pqxdh.Hop4DefBase
import Computational.Proofs.GameHop.Rnd
import VCVio.EvalDist.Monad.Basic

/-!
# Hop 4: Information-Theoretic Zero Advantage of the Final HKDF-PRF Hybrid `F_M`

Proves `hop4_final_zero`: for any setup `S`, cryptographically well-formed primitives `P`, and
arbitrary adversary `A : KeyIndAdversary S`, the final HKDF-PRF hybrid `hndlPrfHybridExp S P M A`
(where `M = S.N_spk_tot * S.N_send_tot`) has exact advantage `0` (`boolBias = 0`).

The proof proceeds by showing that for every non-colliding `tbl ∈ support (sampleHndlTables S P)`:
1. Single-step commutation (`fill_step_commute`): materializing the `secb`-independent deferred
   state `dst : DefState S` via `fill secb dst` commutes with `hndlPrfHybridImpl` versus
   `hndlDeferredImpl` modulo early-abort (`isDeadReal` / `isDeadDef`).
2. Induction over `A.run` (`evalDistEq_simAbortReal_eq_simAbortDef`) yields
   `runFinalPrfOutcome S P tbl A true =ᵈ runFinalPrfOutcome S P tbl A false`.
3. Swapping `secb ← $ᵗ Bool` past the `secb`-independent outcome shows `hndlPrfHybridExpAt S P M A tbl =ᵈ $ᵗ Bool`,
   and therefore `𝒟[hndlPrfHybridExp S P M A].boolBias = 0`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.Pqxdh.Hop4FinalZero

open scoped ENNReal
open OracleComp OracleSpec
open SignalPqxdh (Bytes DRKey Setup Primitives PreKeyBundleInput HandshakeHdr AcceptKeysInput
  SessionId PrincipalEntry SpkBundleEntry OpkEntry KeyIndInitiatorEntry KeyIndRespEntry
  KeyIndState KeyIndQuery KeyIndResponse keyIndSpec KeyIndAdversary
  sampleScalar32 sampleRandom64 sampleCoins32 sampleDRKey96
  encodeEC encodeKEM findHonestPrincipal resolveSigPk isHonestUncorruptedPeer
  checkBundleProvenance checkAndMarkKyberBaseKeySeen koskBundleOk koskSenderOk
  keyIndPartner keyIndPartnerRandKey? recordKeyIndResp
  isKeyIndSessionTestable registerAdvKey pqxdhKeyIndImpl pqxdhKeyIndImpl1KeyReal
  CryptoWellFormedPrimitivesδ)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Defs (allTestedCleanHndl buildDhPrefix
  spkFlatIdx sendOpkFlatIdx sendNoOpkFlatIdx sendSlotIdx pairFlatIdx)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlTables ValidHndlTables sampleHndlTables
  validHndlTables_of_mem_support hasPkCollision hasEkCollision hasCtCollision
  badHndlTable badHndlTable_eq_false_iff acceptKeysPreChecks findHonestBundleIdx
  findHonestCtSlot hndlKemHybridImpl HndlPrfState evalPrfCache liftKeyIndToPrf
  hndlPrfHybridInitiate hndlPrfHybridImpl hndlPrfHybridExpAt hndlPrfHybridExp)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_const evalDistEq_bind_bind_swap
  fillList fillList_keys fillList_find?_eq_none_of_not_mem fillList_find?_isSome_of_mem
  fillList_find?_of_known fillList_congr_known fillList_cons_fresh fillList_cons_known
  fillList_update_known ridList mem_ridList_iff ridList_nodup
  isDeadReal runFinalPrfOutcome simAbortReal evalDistEq_runFinalPrfOutcome_eq_simAbortReal)
open Computational.Proofs.Hndl.Pqxdh.Hop4DefBase (Tag lookupKey DefInitEntry DefRespEntry
  DefState defPartner isDeadDef allTestedCleanDef isDefTestable
  assembleInit assembleResp assembleState prfKnown randKnownFalse randKnown fill addTag
  hndlDeferredInitiate hndlDeferredImpl simAbortDef
  keyIndPartner_assemble isDeadReal_assemble allTestedCleanHndl_assemble
  find?_map_assembleInit find?_map_assembleResp isKeyIndSessionTestable_assemble
  keyIndPartnerRandKey?_assemble find?_partner_assembleInit
  DefInv defInv_empty eq_of_mem_nodup_map defInv_forward_partner_tag defInv_backward_partner_tag
  defInv_init_tag_inj defInv_resp_tag_inj defInv_exposed_tested_disjoint
  randKnownFalse_find_of_tested_init randKnownFalse_find_of_tested_resp
  randKnownFalse_find_eq_none_of_no_tested hndlDeferredImpl_preserves_defInv)

/-! ## 1. Auxiliary support and `lookupKey` / `assembleState` helpers -/

private theorem support_sampleDRKey96_nonempty : (support sampleDRKey96).Nonempty := by
  have hB : SignalPqxdh.word256ToBytes 0 ∈ support SignalPqxdh.sampleBytes32 := by
    unfold SignalPqxdh.sampleBytes32
    rw [support_map]
    exact ⟨0, by simp, rfl⟩
  refine ⟨⟨SignalPqxdh.word256ToBytes 0, SignalPqxdh.word256ToBytes 0, SignalPqxdh.word256ToBytes 0⟩, ?_⟩
  unfold sampleDRKey96
  simp only [mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨_, hB, _, hB, _, hB, rfl⟩

private theorem support_evalPrfCache_nonempty (cache : List (Tag × DRKey)) (t : Tag) :
    (support (evalPrfCache cache t)).Nonempty := by
  unfold evalPrfCache
  cases h : cache.find? (fun p => p.1 == t) with
  | some p => exact ⟨(p.2, cache), by simp⟩
  | none =>
    obtain ⟨dk, hdk⟩ := support_sampleDRKey96_nonempty
    exact ⟨(dk, (t, dk) :: cache), by
      simp only [mem_support_bind_iff, mem_support_pure_iff]
      exact ⟨dk, hdk, rfl⟩⟩

private theorem lookupKey_of_find?_some {α : Type} [BEq α]
    {m : List (α × DRKey)} {k : α} {dk : DRKey}
    (h : m.find? (fun p => p.1 == k) = some (k, dk)) :
    lookupKey m k = dk := by
  unfold lookupKey; rw [h]; rfl

private theorem lookupKey_cons_self {α : Type} [BEq α] [LawfulBEq α]
    (m : List (α × DRKey)) (k : α) (dk : DRKey) :
    lookupKey ((k, dk) :: m) k = dk := by
  unfold lookupKey; simp

private theorem lookupKey_cons_ne {α : Type} [BEq α] [LawfulBEq α]
    (m : List (α × DRKey)) {k k' : α} (dk : DRKey) (hne : k' ≠ k) :
    lookupKey ((k', dk) :: m) k = lookupKey m k := by
  unfold lookupKey
  simp [beq_false_of_ne hne]

private theorem assembleInit_cons_prf {S : Setup} (t : Tag) (dk : DRKey)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (s : DefInitEntry S) (hne : ∀ t', s.tag? = some t' → t ≠ t') :
    assembleInit ((t, dk) :: prfMap) randMap s = assembleInit prfMap randMap s := by
  unfold assembleInit
  cases hT : s.tag? with
  | none => rfl
  | some t' =>
    simp only [lookupKey_cons_ne prfMap dk (hne t' hT)]

private theorem assembleResp_cons_prf {S : Setup} (t : Tag) (dk : DRKey)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (r : DefRespEntry S) (hne : ∀ t', r.tag? = some t' → t ≠ t') :
    assembleResp ((t, dk) :: prfMap) randMap r = assembleResp prfMap randMap r := by
  unfold assembleResp
  cases hT : r.tag? with
  | none => rfl
  | some t' =>
    simp only [lookupKey_cons_ne prfMap dk (hne t' hT)]

private theorem assembleInit_cons_rand {S : Setup} (rid : Nat) (dk : DRKey)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (s : DefInitEntry S) (hne : rid ≠ s.randId) :
    assembleInit prfMap ((rid, dk) :: randMap) s = assembleInit prfMap randMap s := by
  unfold assembleInit
  simp only [lookupKey_cons_ne randMap dk hne]

private theorem assembleResp_cons_rand {S : Setup} (rid : Nat) (dk : DRKey)
    (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey))
    (r : DefRespEntry S) (hne : rid ≠ r.randId) :
    assembleResp prfMap ((rid, dk) :: randMap) r = assembleResp prfMap randMap r := by
  unfold assembleResp
  simp only [lookupKey_cons_ne randMap dk hne]

private theorem map_assembleInit_cons_prf {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst) {t : Tag} (htNot : t ∉ dst.prfTags)
    (dk : DRKey) (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) :
    dst.sessions.map (assembleInit ((t, dk) :: prfMap) randMap) =
      dst.sessions.map (assembleInit prfMap randMap) :=
  List.map_congr_left fun s hs =>
    assembleInit_cons_prf t dk prfMap randMap s fun t' ht' heq =>
      htNot (heq ▸ hInv.init_tag_mem s hs t' ht')

private theorem map_assembleResp_cons_prf {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst) {t : Tag} (htNot : t ∉ dst.prfTags)
    (dk : DRKey) (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) :
    dst.respSessions.map (assembleResp ((t, dk) :: prfMap) randMap) =
      dst.respSessions.map (assembleResp prfMap randMap) :=
  List.map_congr_left fun r hr =>
    assembleResp_cons_prf t dk prfMap randMap r fun t' ht' heq =>
      htNot (heq ▸ hInv.resp_tag_mem r hr t' ht')

private theorem map_assembleInit_cons_rand {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst)
    (dk : DRKey) (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) :
    dst.sessions.map (assembleInit prfMap ((dst.nextRid, dk) :: randMap)) =
      dst.sessions.map (assembleInit prfMap randMap) :=
  List.map_congr_left fun s hs =>
    assembleInit_cons_rand dst.nextRid dk prfMap randMap s
      (Nat.ne_of_gt (hInv.init_rid_lt s hs))

private theorem map_assembleResp_cons_rand {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst)
    (dk : DRKey) (prfMap : List (Tag × DRKey)) (randMap : List (Nat × DRKey)) :
    dst.respSessions.map (assembleResp prfMap ((dst.nextRid, dk) :: randMap)) =
      dst.respSessions.map (assembleResp prfMap randMap) :=
  List.map_congr_left fun r hr =>
    assembleResp_cons_rand dst.nextRid dk prfMap randMap r
      (Nat.ne_of_gt (hInv.resp_rid_lt r hr))

private theorem randKnown_find?_nextRid {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst) (secb : Bool) :
    (randKnown secb dst).find? (fun p => p.1 == dst.nextRid) = none := by
  cases secb
  · exact randKnownFalse_find_eq_none_of_no_tested
      (fun s hs hEq => absurd hEq (Nat.ne_of_lt (hInv.init_rid_lt s hs)))
      (fun r hr hEq => absurd hEq (Nat.ne_of_lt (hInv.resp_rid_lt r hr)))
  · rfl

private theorem prfKnown_find?_of_not_mem {S : Setup} {P : Primitives} {tbl : HndlTables S}
    {dst : DefState S} (hInv : DefInv S P tbl dst) (secb : Bool) {t : Tag}
    (htNot : t ∉ dst.prfTags) :
    (prfKnown secb dst).find? (fun p => p.1 == t) = none := by
  rw [List.find?_eq_none]
  intro p hp
  cases secb
  · simp only [prfKnown, Bool.false_eq_true, ↓reduceIte] at hp
    have hne : p.1 ≠ t := fun h => htNot (h ▸ hInv.exposed_mem p hp)
    simp [beq_false_of_ne hne]
  · simp only [prfKnown, ↓reduceIte, List.mem_append] at hp
    have hne : p.1 ≠ t := fun h => by
      rcases hp with hE | hT
      · exact htNot (h ▸ hInv.exposed_mem p hE)
      · exact htNot (h ▸ hInv.tested_mem p hT)
    simp [beq_false_of_ne hne]

private theorem evalPrfCache_of_mem_fillList {S : Setup} {dst : DefState S} {secb : Bool}
    {prfMap : List (Tag × DRKey)}
    (hMem : prfMap ∈ support (fillList (prfKnown secb dst) dst.prfTags))
    {t : Tag} (ht : t ∈ dst.prfTags) :
    evalPrfCache prfMap t = pure (lookupKey prfMap t, prfMap) := by
  have hSome := fillList_find?_isSome_of_mem hMem ht
  unfold evalPrfCache lookupKey
  cases hF : prfMap.find? (fun p => p.1 == t) with
  | none => simp [hF] at hSome
  | some p => simp

private theorem evalPrfCache_of_not_mem_fillList {S : Setup} {dst : DefState S} {secb : Bool}
    {prfMap : List (Tag × DRKey)}
    (hMem : prfMap ∈ support (fillList (prfKnown secb dst) dst.prfTags))
    {t : Tag} (htNot : t ∉ dst.prfTags) :
    evalPrfCache prfMap t = (sampleDRKey96 >>= fun dk => pure (dk, (t, dk) :: prfMap)) := by
  have hNone := fillList_find?_eq_none_of_not_mem hMem htNot
  unfold evalPrfCache
  rw [hNone]

/-! ## 2. Shared helpers for exposing/testing a tag and `randKnownFalse` updates -/

/-- When a step adds `(t, _)` to `exposed` (via `evalPrfCache dst.exposed t`) while preserving
`DefInv` and keeping `isDeadDef = false`, `t` cannot already be in `dst.tested`. -/
private theorem tested_find?_none_of_alive_expose {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false)
    {dst' : DefState S} (hInv' : DefInv S P tbl dst') (hAlive' : isDeadDef P tbl dst' = false)
    {t : Tag} (hExpSome : (dst'.exposed.find? (fun p => p.1 == t)).isSome = true) :
    dst'.tested.find? (fun p => p.1 == t) = none :=
  defInv_exposed_tested_disjoint hWf hVal hNoPk hInv' hAlive' hExpSome

/-- When a step adds `(t, _)` to `tested` (via `evalPrfCache dst.tested t`) while preserving
`DefInv` and keeping `isDeadDef = false`, `t` cannot already be in `dst.exposed`. -/
private theorem exposed_find?_none_of_alive_test {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false)
    {dst' : DefState S} (hInv' : DefInv S P tbl dst') (hAlive' : isDeadDef P tbl dst' = false)
    {t : Tag} (hTstSome : (dst'.tested.find? (fun p => p.1 == t)).isSome = true) :
    dst'.exposed.find? (fun p => p.1 == t) = none := by
  cases hE : dst'.exposed.find? (fun p => p.1 == t) with
  | none => rfl
  | some p =>
    exfalso
    have hNone := defInv_exposed_tested_disjoint (t := t) hWf hVal hNoPk hInv' hAlive' (by simp [hE])
    rw [hNone] at hTstSome
    simp at hTstSome

/-- Core commutation for exposing a tag `t ∈ dst.prfTags` when `dst.tested.find? t = none`.
Pulls `lookupKey prfMap t` out of `fillList (prfKnown secb dst) dst.prfTags` and matches
`evalPrfCache dst.exposed t` followed by `fillList (prfKnown secb { dst with exposed := exposed' }) dst.prfTags`. -/
private theorem fillList_expose_existing_tag {S : Setup} (secb : Bool) (dst : DefState S)
    (hNd : dst.prfTags.Nodup) {t : Tag} (ht : t ∈ dst.prfTags)
    (hNotTst : dst.tested.find? (fun p => p.1 == t) = none)
    {α : Type} (cont : DRKey → List (Tag × DRKey) → ProbComp α) :
    (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
      cont (lookupKey prfMap t) prfMap) =ᵈ
    (evalPrfCache dst.exposed t >>= fun (dk, exposed') =>
      fillList (prfKnown secb { dst with exposed := exposed' }) dst.prfTags >>= fun prfMap =>
        cont dk prfMap) := by
  cases hExp : dst.exposed.find? (fun p => p.1 == t) with
  | some p =>
    have hpKey : p.1 = t := by simpa using List.find?_some hExp
    have hExp' : dst.exposed.find? (fun q => q.1 == t) = some (t, p.2) := by
      rw [hExp, ← hpKey]
    have hKnown : (prfKnown secb dst).find? (fun q => q.1 == t) = some (t, p.2) := by
      cases secb
      · simp only [prfKnown, Bool.false_eq_true, ↓reduceIte, hExp']
      · simp only [prfKnown, ↓reduceIte, List.find?_append, hExp', Option.some_or]
    unfold evalPrfCache
    simp only [hExp, pure_bind]
    refine evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_
    have hFind := fillList_find?_of_known hPrf ht hKnown
    rw [lookupKey_of_find?_some hFind]
  | none =>
    have hKnownNone : (prfKnown secb dst).find? (fun q => q.1 == t) = none := by
      cases secb
      · simp only [prfKnown, Bool.false_eq_true, ↓reduceIte, hExp]
      · simp only [prfKnown, ↓reduceIte, List.find?_append, hExp, hNotTst, Option.none_or]
    have hUpd := fillList_update_known (prfKnown secb dst) dst.prfTags hNd t ht hKnownNone
    have hBind := hUpd.bind_left (fun r : DRKey × List (Tag × DRKey) => cont r.1 r.2)
    simp only [bind_assoc, pure_bind] at hBind
    refine hBind.trans ?_
    unfold evalPrfCache
    simp only [hExp, bind_assoc, pure_bind]
    refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
    have hPK : prfKnown secb { dst with exposed := (t, dk) :: dst.exposed } =
        (t, dk) :: prfKnown secb dst := by
      cases secb <;> rfl
    rw [hPK]

/-- Core commutation for introducing a fresh tag `t ∉ dst.prfTags` AND exposing it immediately
(`findHonestPrincipal = none` on `initiate` or `accept`). -/
private theorem fillList_expose_fresh_tag {S : Setup} {P : Primitives} {tbl : HndlTables S}
    (secb : Bool) (dst : DefState S) (hInv : DefInv S P tbl dst)
    {t : Tag} (htNot : t ∉ dst.prfTags)
    {α : Type} (cont : DRKey → List (Tag × DRKey) → ProbComp α) :
    (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
      sampleDRKey96 >>= fun dk => cont dk ((t, dk) :: prfMap)) =ᵈ
    (evalPrfCache dst.exposed t >>= fun (dk, exposed') =>
      fillList (prfKnown secb { dst with exposed := exposed' }) (t :: dst.prfTags) >>= fun prfMap =>
        cont dk prfMap) := by
  have hExpNone : dst.exposed.find? (fun p => p.1 == t) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have hne : p.1 ≠ t := fun h => htNot (h ▸ hInv.exposed_mem p hp)
    simp [beq_false_of_ne hne]
  unfold evalPrfCache
  simp only [hExpNone, bind_assoc, pure_bind]
  refine (evalDistEq_bind_bind_swap (fillList (prfKnown secb dst) dst.prfTags) sampleDRKey96 _).trans ?_
  refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
  have hPK : prfKnown secb { dst with exposed := (t, dk) :: dst.exposed } =
      (t, dk) :: prfKnown secb dst := by
    cases secb <;> rfl
  rw [hPK]
  simpa only [bind_assoc, pure_bind] using
    (fillList_cons_known (prfKnown secb dst) t dk dst.prfTags htNot).symm.bind_left
      (fun prfMap => cont dk prfMap)

/-! ## 3. Shared commutation helpers for `initiate`, `accept`, `testSession`, `revealSessionKey` -/

/-- Updating `dst` without modifying `(sessions, respSessions, nextRid, prfTags, exposed, tested)`
preserves `isDeadDef`, `prfKnown`, and `randKnown`, so `fill` commutes with deterministic or
independent-sampling metadata updates (`initPrin`, `corruptIK`, `genSPK`, `genOPK`, `revealSpkSk`,
`registerKey`, `roQuery`, `revealDhSecrets`). -/
private theorem fill_commute_meta_det {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (secb : Bool) (dst dst' : DefState S) (out : KeyIndResponse)
    (hAlive : isDeadDef P tbl dst = false)
    (hSame : dst'.sessions = dst.sessions ∧ dst'.respSessions = dst.respSessions ∧
      dst'.nextRid = dst.nextRid ∧ dst'.prfTags = dst.prfTags ∧
      dst'.exposed = dst.exposed ∧ dst'.tested = dst.tested)
    (k : KeyIndResponse → HndlPrfState S → ProbComp (Option Bool)) :
    (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
      fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
        if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
        else k out (assembleState secb dst' prfMap randMap)) =ᵈ
    (if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) := by
  have hDead' : isDeadDef P tbl dst' = false := by
    unfold isDeadDef at hAlive ⊢; rw [hSame.1, hSame.2.1]; exact hAlive
  have hPK : prfKnown secb dst' = prfKnown secb dst := by
    cases secb <;> simp [prfKnown, hSame.2.2.2.2.1, hSame.2.2.2.2.2]
  have hRK : randKnown secb dst' = randKnown secb dst := by
    cases secb <;> simp [randKnown, randKnownFalse, hSame.1, hSame.2.1, hSame.2.2.2.2.2]
  rw [hDead']; simp only [Bool.false_eq_true, ↓reduceIte]
  unfold fill
  rw [hPK, hRK, hSame.2.2.2.1, hSame.2.2.1]
  simp only [bind_assoc, pure_bind]
  refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
    evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
  rw [isDeadReal_assemble, hDead']; simp only [Bool.false_eq_true, ↓reduceIte]; rfl

/-- Generic `initiate` commutation once `(detKeyReal, tag?, kemCt)` have been chosen
(for both the honest-bundle `some bIdx` and dishonest-bundle `none` branches). -/
private theorem fill_commute_initiate_tail {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (secb : Bool) (dst : DefState S) (hInv : DefInv S P tbl dst)
    (sid : SessionId S) (sSlot : Fin S.N_send_tot) (bundle : PreKeyBundleInput)
    (uEntry : PrincipalEntry)
    (detKeyReal : DRKey) (tag? : Option Tag) (kemCt : Bytes)
    (hNotTst : ∀ t, tag? = some t → findHonestPrincipal P dst.principals bundle.ikB = none →
      isDeadDef P tbl { dst with
        sessions := ({
          sid := sid, honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB,
          peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
          peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
          spkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).1,
          opkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.1,
          pqspkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2,
          ekASk := tbl.ekSks sSlot,
          fresh := (isHonestUncorruptedPeer P dst.principals bundle.ikB).isSome,
          detKeyReal := detKeyReal, tag? := tag?, randId := 0,
          hdr := ({
            ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
            spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
            pqspkId := bundle.pqspkId, kemCt := kemCt } : HandshakeHdr),
          tested := false, revealed := false } : DefInitEntry S) :: dst.sessions } = false →
      dst.tested.find? (fun p => p.1 == t) = none)
    (k : KeyIndResponse → HndlPrfState S → ProbComp (Option Bool)) :
    let hdr : HandshakeHdr := {
      ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
      spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
      pqspkId := bundle.pqspkId, kemCt := kemCt }
    let honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
    let (spkHon, opkHon, pqspkHon) :=
      checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle
    let prfTags' := match tag? with | some t => addTag dst.prfTags t | none => dst.prfTags
    let sess0 : DefInitEntry S := {
      sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
      peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
      spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
      ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome, detKeyReal := detKeyReal,
      tag? := tag?, randId := 0, hdr := hdr, tested := false, revealed := false }
    let rn := match dst.respSessions.find? (fun r => defPartner P sess0 r) with
      | some r => (r.randId, dst.nextRid)
      | none => (dst.nextRid, dst.nextRid + 1)
    let sessNew : DefInitEntry S := { sess0 with randId := rn.1 }
    (fill secb dst >>= fun pst =>
      (match tag? with
       | some t => evalPrfCache pst.prfCache t
       | none => pure (detKeyReal, pst.prfCache)) >>= fun (drKeyReal, prfCache') =>
        let realSess0 : KeyIndInitiatorEntry S := {
          sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
          peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
          spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
          ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
          drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
        (match keyIndPartnerRandKey? P pst.base.respSessions realSess0 with
         | some dk => pure dk
         | none => sampleDRKey96) >>= fun drKeyRand =>
          let pst' : HndlPrfState S := {
            base := { pst.base with
              sessions := { realSess0 with drKeyRand := drKeyRand } :: pst.base.sessions }
            prfCache := prfCache' }
          let out := match findHonestPrincipal P dst.principals bundle.ikB with
            | some _ => KeyIndResponse.hdrResp hdr
            | none => KeyIndResponse.initUnfreshResp drKeyReal hdr
          if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
    ((match findHonestPrincipal P dst.principals bundle.ikB with
      | some _ =>
        pure (KeyIndResponse.hdrResp hdr, { dst with
          sessions := sessNew :: dst.sessions
          nextRid  := rn.2
          prfTags  := prfTags' })
      | none =>
        (match tag? with
         | some t => evalPrfCache dst.exposed t
         | none => pure (detKeyReal, dst.exposed)) >>= fun (dkOut, exposed') =>
          pure (KeyIndResponse.initUnfreshResp dkOut hdr, { dst with
            sessions := sessNew :: dst.sessions
            nextRid  := rn.2
            prfTags  := prfTags'
            exposed  := exposed' })) >>= fun (out, dst') =>
      if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) := by
  dsimp only
  set hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
    spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
    pqspkId := bundle.pqspkId, kemCt := kemCt }
  set honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
  set spkHon := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).1
  set opkHon := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.1
  set pqspkHon := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2
  set prfTags' := match tag? with | some t => addTag dst.prfTags t | none => dst.prfTags
  set sess0 : DefInitEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
    ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome, detKeyReal := detKeyReal,
    tag? := tag?, randId := 0, hdr := hdr, tested := false, revealed := false }
  set rn := match dst.respSessions.find? (fun r => defPartner P sess0 r) with
    | some r => (r.randId, dst.nextRid)
    | none => (dst.nextRid, dst.nextRid + 1)
  set sessNew : DefInitEntry S := { sess0 with randId := rn.1 }
  let dstBase : DefState S := { dst with
    sessions := sessNew :: dst.sessions
    nextRid  := rn.2
    prfTags  := prfTags' }
  have hDeadIndep : ∀ exposed',
      isDeadDef P tbl { dst with
        sessions := sessNew :: dst.sessions
        nextRid  := rn.2
        prfTags  := prfTags'
        exposed  := exposed' } = isDeadDef P tbl dstBase := fun _ => rfl
  have hDeadBase0 :
      isDeadDef P tbl { dst with
        sessions := sessNew :: dst.sessions
        nextRid  := rn.2
        prfTags  := prfTags' } = isDeadDef P tbl dstBase := rfl
  have hRealDeadEq : ∀ prfMap randMap drKeyReal drKeyRand,
      isDeadReal P tbl { (assembleState secb dst prfMap randMap).base with
        sessions := ({
          sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
          peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
          spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
          ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
          drKeyReal := drKeyReal, drKeyRand := drKeyRand, hdr := hdr, tested := false } :
            KeyIndInitiatorEntry S) ::
          (assembleState secb dst prfMap randMap).base.sessions } = isDeadDef P tbl dstBase := by
    intro prfMap randMap drKeyReal drKeyRand
    have hEq := isDeadReal_assemble P tbl secb dstBase prfMap randMap
    rw [← hEq]
    unfold isDeadReal assembleState
    simp only [List.any_cons, List.any_map]
    rfl
  have hRandKnownSame : ∀ exposed',
      randKnown secb { dstBase with exposed := exposed' } = randKnown secb dst := by
    intro exposed'
    cases secb
    · unfold randKnown randKnownFalse dstBase sessNew sess0
      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
    · rfl
  by_cases hDeadPost : isDeadDef P tbl dstBase = true
  · have hLhs :
        (fill secb dst >>= fun pst =>
          (match tag? with
           | some t => evalPrfCache pst.prfCache t
           | none => pure (detKeyReal, pst.prfCache)) >>= fun (drKeyReal, prfCache') =>
            let realSess0 : KeyIndInitiatorEntry S := {
              sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
              peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
              spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
              ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
              drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
            (match keyIndPartnerRandKey? P pst.base.respSessions realSess0 with
             | some dk => pure dk
             | none => sampleDRKey96) >>= fun drKeyRand =>
              let pst' : HndlPrfState S := {
                base := { pst.base with
                  sessions := { realSess0 with drKeyRand := drKeyRand } :: pst.base.sessions }
                prfCache := prfCache' }
              let out := match findHonestPrincipal P dst.principals bundle.ikB with
                | some _ => KeyIndResponse.hdrResp hdr
                | none => KeyIndResponse.initUnfreshResp drKeyReal hdr
              if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      unfold fill
      simp only [bind_assoc, pure_bind]
      refine (evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun resP _ =>
        evalDistEq_bind_right_of_mem_support _ fun dkRand _ => ?_).trans
        ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun randMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun resP _ =>
            evalDistEq_bind_const _ (pure none)).trans
          ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
            evalDistEq_bind_right_of_mem_support _ fun randMap _ =>
              evalDistEq_bind_const _ (pure none)).trans
            ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
              evalDistEq_bind_const _ (pure none)).trans
              (evalDistEq_bind_const _ (pure none)))))
      rw [hRealDeadEq prfMap randMap resP.1 dkRand, hDeadPost]
      simp only [↓reduceIte]; rfl
    have hRhs :
        ((match findHonestPrincipal P dst.principals bundle.ikB with
          | some _ => pure (KeyIndResponse.hdrResp hdr, dstBase)
          | none =>
            (match tag? with
             | some t => evalPrfCache dst.exposed t
             | none => pure (detKeyReal, dst.exposed)) >>= fun (dkOut, exposed') =>
              pure (KeyIndResponse.initUnfreshResp dkOut hdr,
                { dstBase with exposed := exposed' })) >>= fun (out, dst') =>
          if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      cases findHonestPrincipal P dst.principals bundle.ikB with
      | some _ => simp only [pure_bind, hDeadPost, ↓reduceIte]; rfl
      | none =>
        simp only [bind_assoc, pure_bind]
        refine (evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_).trans
          (evalDistEq_bind_const _ (pure none))
        rcases resE with ⟨dkOut, exposed'⟩
        dsimp only [dstBase]
        rw [hDeadIndep, hDeadPost]; simp only [↓reduceIte]; rfl
    exact hLhs.trans hRhs.symm
  · have hAlivePost : isDeadDef P tbl dstBase = false := Bool.eq_false_iff.mpr hDeadPost
    have hRandStep : ∀ (exposed' : List (Tag × DRKey)) (drKeyReal : DRKey)
        (prfMap' : List (Tag × DRKey)) (out : KeyIndResponse)
        (hDrEq : drKeyReal = match (generalizing := false) tag? with
          | some t => lookupKey prfMap' t | none => detKeyReal)
        (prfMap0 : List (Tag × DRKey))
        (hOldSess : ∀ randMap, dst.sessions.map (assembleInit prfMap0 randMap) =
            dst.sessions.map (assembleInit prfMap' randMap))
        (hOldResp : ∀ randMap, dst.respSessions.map (assembleResp prfMap0 randMap) =
            dst.respSessions.map (assembleResp prfMap' randMap)),
        (fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
          let realSess0 : KeyIndInitiatorEntry S := {
            sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
            peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
            spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
            ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
            drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
          (match keyIndPartnerRandKey? P (dst.respSessions.map (assembleResp prfMap0 randMap)) realSess0 with
           | some dk => pure dk
           | none => sampleDRKey96) >>= fun drKeyRand =>
            k out {
              base := { (assembleState secb dst prfMap0 randMap).base with
                sessions := { realSess0 with drKeyRand := drKeyRand } ::
                  (assembleState secb dst prfMap0 randMap).base.sessions }
              prfCache := prfMap' }) =ᵈ
        (fillList (randKnown secb { dstBase with exposed := exposed' }) (ridList rn.2) >>= fun randMap' =>
          k out (assembleState secb { dstBase with exposed := exposed' } prfMap' randMap')) := by
      intro exposed' drKeyReal prfMap' out hDrEq prfMap0 hOldSess hOldResp
      rw [hRandKnownSame exposed']
      have hPartMatch : ∀ randMap,
          keyIndPartnerRandKey? P (dst.respSessions.map (assembleResp prfMap0 randMap))
            ({ sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
               peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
               peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
               pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
               drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false } :
              KeyIndInitiatorEntry S) =
          (dst.respSessions.find? (fun r => defPartner P sess0 r)).map
            (fun r => lookupKey randMap r.randId) := by
        intro randMap
        have hEq := keyIndPartnerRandKey?_assemble P prfMap0 randMap dst.respSessions sess0
        unfold keyIndPartnerRandKey? at hEq ⊢
        rw [← hEq]
        rfl
      cases hFindR : dst.respSessions.find? (fun r => defPartner P sess0 r) with
      | some r₀ =>
        have hrn : rn = (r₀.randId, dst.nextRid) := by simp [rn, hFindR]
        simp only [hrn]
        refine evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
        rw [hPartMatch randMap, hFindR]
        simp only [Option.map_some, pure_bind]
        have hStEq :
            ({ base := { (assembleState secb dst prfMap0 randMap).base with
                 sessions := ({
                   sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                   peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                   peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                   pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
                   drKeyReal := drKeyReal, drKeyRand := lookupKey randMap r₀.randId,
                   hdr := hdr, tested := false } : KeyIndInitiatorEntry S) ::
                   (assembleState secb dst prfMap0 randMap).base.sessions }
               prfCache := prfMap' } : HndlPrfState S) =
            assembleState secb { dstBase with exposed := exposed' } prfMap' randMap := by
          unfold assembleState dstBase
          dsimp only
          rw [List.map_cons, hOldSess randMap, hOldResp randMap]
          congr 1; congr 1; congr 1
          unfold assembleInit sessNew sess0
          simp only [hrn, hDrEq]; rfl
        rw [hStEq]
      | none =>
        have hrn : rn = (dst.nextRid, dst.nextRid + 1) := by simp [rn, hFindR]
        simp only [hrn]
        have hFresh := fillList_cons_fresh (randKnown secb dst) dst.nextRid
          (ridList dst.nextRid) (randKnown_find?_nextRid hInv secb)
        have hFreshBind := hFresh.bind_left (fun randMap' =>
          k out (assembleState secb { dstBase with exposed := exposed' } prfMap' randMap'))
        simp only [bind_assoc, pure_bind] at hFreshBind
        rw [ridList]
        refine (evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_).trans hFreshBind.symm
        rw [hPartMatch randMap, hFindR]
        simp only [Option.map_none]
        refine evalDistEq_bind_right_of_mem_support _ fun dkRand _ => ?_
        have hStEq :
            ({ base := { (assembleState secb dst prfMap0 randMap).base with
                 sessions := ({
                   sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                   peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                   peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                   pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
                   drKeyReal := drKeyReal, drKeyRand := dkRand, hdr := hdr, tested := false } :
                     KeyIndInitiatorEntry S) ::
                   (assembleState secb dst prfMap0 randMap).base.sessions }
               prfCache := prfMap' } : HndlPrfState S) =
            assembleState secb { dstBase with exposed := exposed' } prfMap' ((dst.nextRid, dkRand) :: randMap) := by
          unfold assembleState dstBase
          dsimp only
          rw [List.map_cons, map_assembleInit_cons_rand hInv dkRand prfMap' randMap,
            map_assembleResp_cons_rand hInv dkRand prfMap' randMap,
            hOldSess randMap, hOldResp randMap]
          congr 1; congr 1; congr 1
          unfold assembleInit sessNew sess0
          simp only [hrn, hDrEq, lookupKey_cons_self]; rfl
        rw [hStEq]
    -- Clean out the `if isDeadReal` on LHS once and for all.
    have hLhsClean :
        (fill secb dst >>= fun pst =>
          (match tag? with
           | some t => evalPrfCache pst.prfCache t
           | none => pure (detKeyReal, pst.prfCache)) >>= fun (drKeyReal, prfCache') =>
            let realSess0 : KeyIndInitiatorEntry S := {
              sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
              peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
              spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
              ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
              drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
            (match keyIndPartnerRandKey? P pst.base.respSessions realSess0 with
             | some dk => pure dk
             | none => sampleDRKey96) >>= fun drKeyRand =>
              let pst' : HndlPrfState S := {
                base := { pst.base with
                  sessions := { realSess0 with drKeyRand := drKeyRand } :: pst.base.sessions }
                prfCache := prfCache' }
              let out := match findHonestPrincipal P dst.principals bundle.ikB with
                | some _ => KeyIndResponse.hdrResp hdr
                | none => KeyIndResponse.initUnfreshResp drKeyReal hdr
              if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
        (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
          (match tag? with
           | some t => evalPrfCache prfMap t
           | none => pure (detKeyReal, prfMap)) >>= fun (drKeyReal, prfCache') =>
            fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
              let realSess0 : KeyIndInitiatorEntry S := {
                sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon,
                ekASk := tbl.ekSks sSlot, fresh := honestPeer.isSome,
                drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
              (match keyIndPartnerRandKey? P (dst.respSessions.map (assembleResp prfMap randMap)) realSess0 with
               | some dk => pure dk
               | none => sampleDRKey96) >>= fun drKeyRand =>
                let out := match findHonestPrincipal P dst.principals bundle.ikB with
                  | some _ => KeyIndResponse.hdrResp hdr
                  | none => KeyIndResponse.initUnfreshResp drKeyReal hdr
                k out {
                  base := { (assembleState secb dst prfMap randMap).base with
                    sessions := { realSess0 with drKeyRand := drKeyRand } ::
                      (assembleState secb dst prfMap randMap).base.sessions }
                  prfCache := prfCache' }) := by
      unfold fill
      simp only [bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ => ?_
      refine (evalDistEq_bind_bind_swap (fillList (randKnown secb dst) (ridList dst.nextRid))
        (match tag? with | some t => evalPrfCache prfMap t | none => pure (detKeyReal, prfMap)) _).trans ?_
      refine evalDistEq_bind_right_of_mem_support _ fun resP _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun dkRand _ => ?_
      rw [hRealDeadEq prfMap randMap resP.1 dkRand, hAlivePost]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    refine hLhsClean.trans ?_
    cases hTag : tag? with
    | none =>
      have hTagsNone : prfTags' = dst.prfTags := by simp [prfTags', hTag]
      have hDrNone : ∀ prfMap, detKeyReal = (match (generalizing := false) tag? with
          | some t => lookupKey prfMap t | none => detKeyReal) := by
        intro _; simp [hTag]
      cases hFP : findHonestPrincipal P dst.principals bundle.ikB <;>
        (simp only [bind_assoc, pure_bind, hDeadBase0, hAlivePost,
          Bool.false_eq_true, ↓reduceIte, fill];
         rw [hTagsNone];
         refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ => ?_;
         have hPK : prfKnown secb dstBase = prfKnown secb dst := rfl;
         simpa only [dstBase, hTagsNone, hPK] using
           hRandStep dst.exposed detKeyReal prfMap _ (hDrNone prfMap) prfMap
             (fun _ => rfl) (fun _ => rfl))
    | some t =>
      have hTagsSome : prfTags' = addTag dst.prfTags t := by simp [prfTags', hTag]
      have hDrSome : ∀ prfMap, lookupKey prfMap t = (match (generalizing := false) tag? with
          | some t => lookupKey prfMap t | none => detKeyReal) := by
        intro _; simp [hTag]
      by_cases htMem : t ∈ dst.prfTags
      · have hAddEq : prfTags' = dst.prfTags := by rw [hTagsSome]; unfold addTag; simp [htMem]
        cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
        | some _ =>
          simp only [pure_bind, hDeadBase0, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill, bind_assoc]
          rw [hAddEq]
          refine evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_
          rw [evalPrfCache_of_mem_fillList hPrf htMem]
          simp only [pure_bind]
          have hPK : prfKnown secb dstBase = prfKnown secb dst := rfl
          simpa only [dstBase, hAddEq, hPK] using
            hRandStep dst.exposed (lookupKey prfMap t) prfMap (.hdrResp hdr) (hDrSome prfMap)
              prfMap (fun _ => rfl) (fun _ => rfl)
        | none =>
          simp only [bind_assoc, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true,
            ↓reduceIte, fill]
          have hNotTstVal : dst.tested.find? (fun p => p.1 == t) = none :=
            hNotTst t hTag hFP hAlivePost
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_).trans
            ((fillList_expose_existing_tag secb dst hInv.prfTags_nodup htMem hNotTstVal
              (fun dk prfMap =>
                fillList (randKnown secb dst) (ridList rn.2) >>= fun randMap' =>
                  k (.initUnfreshResp dk hdr)
                    (assembleState secb { dstBase with exposed := dst.exposed } prfMap randMap'))).trans ?_)
          · rw [evalPrfCache_of_mem_fillList hPrf htMem]
            simp only [pure_bind]
            simpa only [hRandKnownSame dst.exposed] using
              hRandStep dst.exposed (lookupKey prfMap t) prfMap
                (.initUnfreshResp (lookupKey prfMap t) hdr) (hDrSome prfMap) prfMap
                (fun _ => rfl) (fun _ => rfl)
          · refine evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_
            have hPK : prfKnown secb { dstBase with exposed := resE.2 } =
                prfKnown secb { dst with exposed := resE.2 } := rfl
            have hRKS := hRandKnownSame resE.2
            dsimp only [dstBase] at hPK hRKS ⊢
            rw [hPK, hRKS, hAddEq]
            rfl
      · have hAddEq : prfTags' = t :: dst.prfTags := by rw [hTagsSome]; unfold addTag; simp [htMem]
        cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
        | some _ =>
          simp only [pure_bind, hDeadBase0, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill, bind_assoc]
          have hPK : prfKnown secb dstBase = prfKnown secb dst := rfl
          dsimp only [dstBase] at hPK ⊢
          rw [hPK, hAddEq]
          have hFresh := fillList_cons_fresh (prfKnown secb dst) t dst.prfTags
            (prfKnown_find?_of_not_mem hInv secb htMem)
          have hFreshBind := hFresh.bind_left (fun prfMap' =>
            fillList (randKnown secb dstBase) (ridList rn.2) >>= fun randMap' =>
              k (.hdrResp hdr) (assembleState secb dstBase prfMap' randMap'))
          simp only [bind_assoc, pure_bind] at hFreshBind
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_).trans hFreshBind.symm
          rw [evalPrfCache_of_not_mem_fillList hPrf htMem]
          simp only [bind_assoc, pure_bind]
          refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
          simpa only [dstBase, hAddEq, hPK] using
            hRandStep dst.exposed dk ((t, dk) :: prfMap) (.hdrResp hdr)
              (by rw [← hDrSome, lookupKey_cons_self]) prfMap
              (fun randMap => (map_assembleInit_cons_prf hInv htMem dk prfMap randMap).symm)
              (fun randMap => (map_assembleResp_cons_prf hInv htMem dk prfMap randMap).symm)
        | none =>
          simp only [bind_assoc, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true,
            ↓reduceIte, fill]
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_).trans
            ((fillList_expose_fresh_tag secb dst hInv htMem
              (fun dk prfMap' =>
                fillList (randKnown secb dst) (ridList rn.2) >>= fun randMap' =>
                  k (.initUnfreshResp dk hdr)
                    (assembleState secb { dstBase with exposed := dst.exposed } prfMap' randMap'))).trans ?_)
          · rw [evalPrfCache_of_not_mem_fillList hPrf htMem]
            simp only [bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
            simpa only [hRandKnownSame dst.exposed] using
              hRandStep dst.exposed dk ((t, dk) :: prfMap) (.initUnfreshResp dk hdr)
                (by rw [← hDrSome, lookupKey_cons_self]) prfMap
                (fun randMap => (map_assembleInit_cons_prf hInv htMem dk prfMap randMap).symm)
                (fun randMap => (map_assembleResp_cons_prf hInv htMem dk prfMap randMap).symm)
          · refine evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_
            have hPK : prfKnown secb { dstBase with exposed := resE.2 } =
                prfKnown secb { dst with exposed := resE.2 } := rfl
            have hRKS := hRandKnownSame resE.2
            dsimp only [dstBase] at hPK hRKS ⊢
            rw [hPK, hRKS, hAddEq]
            rfl

/-- Generic `accept` commutation once `(detKeyReal, tag?)` and the updated
`(opkEntries', usedOpk', usedNoOpk', seen')` have been determined. -/
private theorem fill_commute_accept_tail {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (secb : Bool) (dst : DefState S) (hInv : DefInv S P tbl dst)
    (sid : SessionId S) (respIkPk spkPk : Bytes) (opkPk? : Option Bytes) (pqspkPk : Bytes)
    (hdr : HandshakeHdr)
    (opkEntries' : List ((Nat × Nat × Nat) × OpkEntry))
    (usedOpk' usedNoOpk' : List (Nat × Nat × Nat))
    (seen' : List (Nat × UInt32 × UInt32 × Bytes))
    (detKeyReal : DRKey) (tag? : Option Tag)
    (hNotTst : ∀ t, tag? = some t → findHonestPrincipal P dst.principals hdr.ikAPk = none →
      isDeadDef P tbl { dst with
        respSessions := ({
          sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
          pqspkPk := pqspkPk, hdr := hdr,
          senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
          detKeyReal := detKeyReal, tag? := tag?, randId := 0,
          tested := false, revealed := false } : DefRespEntry S) :: dst.respSessions } = false →
      dst.tested.find? (fun p => p.1 == t) = none)
    (k : KeyIndResponse → HndlPrfState S → ProbComp (Option Bool)) :
    let senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome
    let prfTags' := match tag? with | some t => addTag dst.prfTags t | none => dst.prfTags
    let resp0 : DefRespEntry S := {
      sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
      pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
      detKeyReal := detKeyReal, tag? := tag?, randId := 0, tested := false, revealed := false }
    let rn := match dst.sessions.find? (fun s => defPartner P s resp0) with
      | some s => (s.randId, dst.nextRid)
      | none => (dst.nextRid, dst.nextRid + 1)
    let respNew : DefRespEntry S := { resp0 with randId := rn.1 }
    (fill secb dst >>= fun pst =>
      (match tag? with
       | some t => evalPrfCache pst.prfCache t
       | none => pure (detKeyReal, pst.prfCache)) >>= fun (drKey, prfCache') =>
        let stMid : KeyIndState S := { pst.base with
          opkEntries        := opkEntries'
          usedRecvOPK       := usedOpk'
          usedRecvNoOPK     := usedNoOpk'
          seenKyberBaseKeys := seen' }
        let realResp0 : KeyIndRespEntry S := {
          sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
          pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
          drKeyReal := drKey, drKeyRand := drKey }
        ((recordKeyIndResp S P realResp0).run stMid) >>= fun ((), stFinal) =>
          let pst' : HndlPrfState S := { base := stFinal, prfCache := prfCache' }
          let out := match findHonestPrincipal P dst.principals hdr.ikAPk with
            | some _ => KeyIndResponse.acceptFreshResp
            | none => KeyIndResponse.drKeyResp drKey
          if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
    ((match findHonestPrincipal P dst.principals hdr.ikAPk with
      | some _ =>
        pure (KeyIndResponse.acceptFreshResp, { dst with
          opkEntries        := opkEntries'
          usedRecvOPK       := usedOpk'
          usedRecvNoOPK     := usedNoOpk'
          seenKyberBaseKeys := seen'
          respSessions      := respNew :: dst.respSessions
          nextRid           := rn.2
          prfTags           := prfTags' })
      | none =>
        (match tag? with
         | some t => evalPrfCache dst.exposed t
         | none => pure (detKeyReal, dst.exposed)) >>= fun (dkOut, exposed') =>
          pure (KeyIndResponse.drKeyResp dkOut, { dst with
            opkEntries        := opkEntries'
            usedRecvOPK       := usedOpk'
            usedRecvNoOPK     := usedNoOpk'
            seenKyberBaseKeys := seen'
            respSessions      := respNew :: dst.respSessions
            nextRid           := rn.2
            prfTags           := prfTags'
            exposed           := exposed' })) >>= fun (out, dst') =>
      if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) := by
  dsimp only
  set senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome
  set prfTags' := match tag? with | some t => addTag dst.prfTags t | none => dst.prfTags
  set resp0 : DefRespEntry S := {
    sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
    pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
    detKeyReal := detKeyReal, tag? := tag?, randId := 0, tested := false, revealed := false }
  set rn := match dst.sessions.find? (fun s => defPartner P s resp0) with
    | some s => (s.randId, dst.nextRid)
    | none => (dst.nextRid, dst.nextRid + 1)
  set respNew : DefRespEntry S := { resp0 with randId := rn.1 }
  let dstBase : DefState S := { dst with
    opkEntries        := opkEntries'
    usedRecvOPK       := usedOpk'
    usedRecvNoOPK     := usedNoOpk'
    seenKyberBaseKeys := seen'
    respSessions      := respNew :: dst.respSessions
    nextRid           := rn.2
    prfTags           := prfTags' }
  have hDeadIndep : ∀ exposed',
      isDeadDef P tbl { dst with
        opkEntries        := opkEntries'
        usedRecvOPK       := usedOpk'
        usedRecvNoOPK     := usedNoOpk'
        seenKyberBaseKeys := seen'
        respSessions      := respNew :: dst.respSessions
        nextRid           := rn.2
        prfTags           := prfTags'
        exposed           := exposed' } = isDeadDef P tbl dstBase := fun _ => rfl
  have hDeadBase0 :
      isDeadDef P tbl { dst with
        opkEntries        := opkEntries'
        usedRecvOPK       := usedOpk'
        usedRecvNoOPK     := usedNoOpk'
        seenKyberBaseKeys := seen'
        respSessions      := respNew :: dst.respSessions
        nextRid           := rn.2
        prfTags           := prfTags' } = isDeadDef P tbl dstBase := rfl
  have hRecordUnfold : ∀ (stMid : KeyIndState S) (r0 : KeyIndRespEntry S) {β : Type}
      (f : KeyIndState S → ProbComp β),
      ((recordKeyIndResp S P r0).run stMid >>= fun x => f x.2) =
      ((match stMid.sessions.find? (fun s => keyIndPartner P s r0) with
        | some s => pure s.drKeyRand
        | none => sampleDRKey96) >>= fun dkRand =>
          f { stMid with respSessions := { r0 with drKeyRand := dkRand } :: stMid.respSessions }) := by
    intro stMid r0 β f
    unfold recordKeyIndResp
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases stMid.sessions.find? (fun s => keyIndPartner P s r0) <;>
      simp [StateT.run_set]
  have hRealDeadEq : ∀ prfMap randMap drKey drKeyRand,
      isDeadReal P tbl { (assembleState secb dst prfMap randMap).base with
        opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
        seenKyberBaseKeys := seen',
        respSessions := ({
          sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
          pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
          drKeyReal := drKey, drKeyRand := drKeyRand } : KeyIndRespEntry S) ::
          (assembleState secb dst prfMap randMap).base.respSessions } = isDeadDef P tbl dstBase := by
    intro prfMap randMap drKey drKeyRand
    have hEq := isDeadReal_assemble P tbl secb dstBase prfMap randMap
    rw [← hEq]
    unfold isDeadReal assembleState
    simp only [List.any_cons, List.any_map]
    rfl
  have hRandKnownSame : ∀ exposed',
      randKnown secb { dstBase with exposed := exposed' } = randKnown secb dst := by
    intro exposed'
    cases secb
    · unfold randKnown randKnownFalse dstBase respNew resp0
      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
    · rfl
  by_cases hDeadPost : isDeadDef P tbl dstBase = true
  · have hLhs :
        (fill secb dst >>= fun pst =>
          (match tag? with
           | some t => evalPrfCache pst.prfCache t
           | none => pure (detKeyReal, pst.prfCache)) >>= fun (drKey, prfCache') =>
            let stMid : KeyIndState S := { pst.base with
              opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
              seenKyberBaseKeys := seen' }
            let realResp0 : KeyIndRespEntry S := {
              sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
              pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
              drKeyReal := drKey, drKeyRand := drKey }
            ((recordKeyIndResp S P realResp0).run stMid) >>= fun ((), stFinal) =>
              let pst' : HndlPrfState S := { base := stFinal, prfCache := prfCache' }
              let out := match findHonestPrincipal P dst.principals hdr.ikAPk with
                | some _ => KeyIndResponse.acceptFreshResp
                | none => KeyIndResponse.drKeyResp drKey
              if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      unfold fill
      simp only [bind_assoc, pure_bind]
      refine (evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun resP _ => ?_).trans
        ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun randMap _ =>
            evalDistEq_bind_const _ (pure none)).trans
          ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
            evalDistEq_bind_const _ (pure none)).trans
            (evalDistEq_bind_const _ (pure none))))
      rw [hRecordUnfold _ _ (fun stFinal =>
        if isDeadReal P tbl stFinal then pure none
        else k (match findHonestPrincipal P dst.principals hdr.ikAPk with
          | some _ => KeyIndResponse.acceptFreshResp
          | none => KeyIndResponse.drKeyResp resP.1) { base := stFinal, prfCache := resP.2 })]
      refine (evalDistEq_bind_right_of_mem_support _ fun dkRand _ => ?_).trans
        (evalDistEq_bind_const _ (pure none))
      dsimp only
      rw [hRealDeadEq prfMap randMap resP.1 dkRand, hDeadPost]
      simp only [↓reduceIte]; rfl
    have hRhs :
        ((match findHonestPrincipal P dst.principals hdr.ikAPk with
          | some _ => pure (KeyIndResponse.acceptFreshResp, dstBase)
          | none =>
            (match tag? with
             | some t => evalPrfCache dst.exposed t
             | none => pure (detKeyReal, dst.exposed)) >>= fun (dkOut, exposed') =>
              pure (KeyIndResponse.drKeyResp dkOut, { dstBase with exposed := exposed' })) >>=
          fun (out, dst') => if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      cases findHonestPrincipal P dst.principals hdr.ikAPk with
      | some _ => simp only [pure_bind, hDeadPost, ↓reduceIte]; rfl
      | none =>
        simp only [bind_assoc, pure_bind]
        refine (evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_).trans
          (evalDistEq_bind_const _ (pure none))
        rcases resE with ⟨dkOut, exposed'⟩
        dsimp only [dstBase]
        rw [hDeadIndep, hDeadPost]; simp only [↓reduceIte]; rfl
    exact hLhs.trans hRhs.symm
  · have hAlivePost : isDeadDef P tbl dstBase = false := Bool.eq_false_iff.mpr hDeadPost
    have hRandStep : ∀ (exposed' : List (Tag × DRKey)) (drKey : DRKey)
        (prfMap' : List (Tag × DRKey)) (out : KeyIndResponse)
        (hDrEq : drKey = match (generalizing := false) tag? with
          | some t => lookupKey prfMap' t | none => detKeyReal)
        (prfMap0 : List (Tag × DRKey))
        (hOldSess : ∀ randMap, dst.sessions.map (assembleInit prfMap0 randMap) =
            dst.sessions.map (assembleInit prfMap' randMap))
        (hOldResp : ∀ randMap, dst.respSessions.map (assembleResp prfMap0 randMap) =
            dst.respSessions.map (assembleResp prfMap' randMap)),
        (fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
          let stMid : KeyIndState S := { (assembleState secb dst prfMap0 randMap).base with
            opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
            seenKyberBaseKeys := seen' }
          let realResp0 : KeyIndRespEntry S := {
            sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
            pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
            drKeyReal := drKey, drKeyRand := drKey }
          (match stMid.sessions.find? (fun s => keyIndPartner P s realResp0) with
           | some s => pure s.drKeyRand
           | none => sampleDRKey96) >>= fun dkRand =>
            k out {
              base := { stMid with
                respSessions := { realResp0 with drKeyRand := dkRand } :: stMid.respSessions }
              prfCache := prfMap' }) =ᵈ
        (fillList (randKnown secb { dstBase with exposed := exposed' }) (ridList rn.2) >>= fun randMap' =>
          k out (assembleState secb { dstBase with exposed := exposed' } prfMap' randMap')) := by
      intro exposed' drKey prfMap' out hDrEq prfMap0 hOldSess hOldResp
      rw [hRandKnownSame exposed']
      have hPartMatch : ∀ randMap,
          (dst.sessions.map (assembleInit prfMap0 randMap)).find? (fun s =>
            keyIndPartner P s ({
              sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
              pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
              drKeyReal := drKey, drKeyRand := drKey } : KeyIndRespEntry S)) =
          (dst.sessions.find? (fun s => defPartner P s resp0)).map
            (assembleInit prfMap0 randMap) := by
        intro randMap
        exact find?_partner_assembleInit P prfMap0 randMap dst.sessions resp0
      cases hFindS : dst.sessions.find? (fun s => defPartner P s resp0) with
      | some s₀ =>
        have hrn : rn = (s₀.randId, dst.nextRid) := by simp [rn, hFindS]
        simp only [hrn]
        refine evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
        dsimp only [assembleState]
        rw [hPartMatch randMap, hFindS]
        simp only [Option.map_some, pure_bind]
        have hStEq :
            ({ base :=
                 { secb := secb, principals := dst.principals, spkBundles := dst.spkBundles,
                   opkEntries := opkEntries',
                   sessions := dst.sessions.map (assembleInit prfMap0 randMap),
                   respSessions := ({
                     sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
                     pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
                     drKeyReal := drKey, drKeyRand := (assembleInit prfMap0 randMap s₀).drKeyRand } :
                       KeyIndRespEntry S) ::
                     dst.respSessions.map (assembleResp prfMap0 randMap),
                   usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
                   seenKyberBaseKeys := seen', roCache := dst.roCache, advKeys := dst.advKeys }
               prfCache := prfMap' } : HndlPrfState S) =
            assembleState secb { dstBase with exposed := exposed' } prfMap' randMap := by
          unfold assembleState dstBase
          dsimp only
          rw [List.map_cons, hOldSess randMap, hOldResp randMap]
          congr 1; congr 1; congr 1
          unfold assembleResp respNew resp0
          simp only [hrn, hDrEq, assembleInit]; rfl
        rw [hStEq]; rfl
      | none =>
        have hrn : rn = (dst.nextRid, dst.nextRid + 1) := by simp [rn, hFindS]
        simp only [hrn]
        have hFresh := fillList_cons_fresh (randKnown secb dst) dst.nextRid
          (ridList dst.nextRid) (randKnown_find?_nextRid hInv secb)
        have hFreshBind := hFresh.bind_left (fun randMap' =>
          k out (assembleState secb { dstBase with exposed := exposed' } prfMap' randMap'))
        simp only [bind_assoc, pure_bind] at hFreshBind
        rw [ridList]
        refine (evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_).trans hFreshBind.symm
        dsimp only [assembleState]
        rw [hPartMatch randMap, hFindS]
        simp only [Option.map_none]
        refine evalDistEq_bind_right_of_mem_support _ fun dkRand _ => ?_
        have hStEq :
            ({ base :=
                 { secb := secb, principals := dst.principals, spkBundles := dst.spkBundles,
                   opkEntries := opkEntries',
                   sessions := dst.sessions.map (assembleInit prfMap0 randMap),
                   respSessions := ({
                     sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
                     pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
                     drKeyReal := drKey, drKeyRand := dkRand } : KeyIndRespEntry S) ::
                     dst.respSessions.map (assembleResp prfMap0 randMap),
                   usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
                   seenKyberBaseKeys := seen', roCache := dst.roCache, advKeys := dst.advKeys }
               prfCache := prfMap' } : HndlPrfState S) =
            assembleState secb { dstBase with exposed := exposed' } prfMap' ((dst.nextRid, dkRand) :: randMap) := by
          unfold assembleState dstBase
          dsimp only
          rw [List.map_cons, map_assembleInit_cons_rand hInv dkRand prfMap' randMap,
            map_assembleResp_cons_rand hInv dkRand prfMap' randMap,
            hOldSess randMap, hOldResp randMap]
          congr 1; congr 1; congr 1
          unfold assembleResp respNew resp0
          simp only [hrn, hDrEq, lookupKey_cons_self]; rfl
        rw [hStEq]; rfl
    have hLhsClean :
        (fill secb dst >>= fun pst =>
          (match tag? with
           | some t => evalPrfCache pst.prfCache t
           | none => pure (detKeyReal, pst.prfCache)) >>= fun (drKey, prfCache') =>
            let stMid : KeyIndState S := { pst.base with
              opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
              seenKyberBaseKeys := seen' }
            let realResp0 : KeyIndRespEntry S := {
              sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
              pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
              drKeyReal := drKey, drKeyRand := drKey }
            ((recordKeyIndResp S P realResp0).run stMid) >>= fun ((), stFinal) =>
              let pst' : HndlPrfState S := { base := stFinal, prfCache := prfCache' }
              let out := match findHonestPrincipal P dst.principals hdr.ikAPk with
                | some _ => KeyIndResponse.acceptFreshResp
                | none => KeyIndResponse.drKeyResp drKey
              if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
        (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
          (match tag? with
           | some t => evalPrfCache prfMap t
           | none => pure (detKeyReal, prfMap)) >>= fun (drKey, prfCache') =>
            fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
              let stMid : KeyIndState S := { (assembleState secb dst prfMap randMap).base with
                opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
                seenKyberBaseKeys := seen' }
              let realResp0 : KeyIndRespEntry S := {
                sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
                pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
                drKeyReal := drKey, drKeyRand := drKey }
              (match stMid.sessions.find? (fun s => keyIndPartner P s realResp0) with
               | some s => pure s.drKeyRand
               | none => sampleDRKey96) >>= fun dkRand =>
                let out := match findHonestPrincipal P dst.principals hdr.ikAPk with
                  | some _ => KeyIndResponse.acceptFreshResp
                  | none => KeyIndResponse.drKeyResp drKey
                k out {
                  base := { stMid with
                    respSessions := { realResp0 with drKeyRand := dkRand } :: stMid.respSessions }
                  prfCache := prfCache' }) := by
      unfold fill
      simp only [bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ => ?_
      have hSwap := evalDistEq_bind_bind_swap
        (fillList (randKnown secb dst) (ridList dst.nextRid))
        (match tag? with | some t => evalPrfCache prfMap t | none => pure (detKeyReal, prfMap))
        (fun randMap resP =>
          let stMid : KeyIndState S := { (assembleState secb dst prfMap randMap).base with
            opkEntries := opkEntries', usedRecvOPK := usedOpk', usedRecvNoOPK := usedNoOpk',
            seenKyberBaseKeys := seen' }
          let realResp0 : KeyIndRespEntry S := {
            sid := sid, respIkPk := respIkPk, spkPk := spkPk, opkPk? := opkPk?,
            pqspkPk := pqspkPk, hdr := hdr, senderHonest := senderHonest,
            drKeyReal := resP.1, drKeyRand := resP.1 }
          ((recordKeyIndResp S P realResp0).run stMid) >>= fun ((), stFinal) =>
            let pst' : HndlPrfState S := { base := stFinal, prfCache := resP.2 }
            let out := match findHonestPrincipal P dst.principals hdr.ikAPk with
              | some _ => KeyIndResponse.acceptFreshResp
              | none => KeyIndResponse.drKeyResp resP.1
            if isDeadReal P tbl pst'.base then pure none else k out pst')
      refine hSwap.trans ?_
      refine evalDistEq_bind_right_of_mem_support _ fun resP _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
      rcases resP with ⟨drKey, prfCache'⟩
      dsimp only
      rw [hRecordUnfold _ _ (fun stFinal =>
        if isDeadReal P tbl stFinal then pure none
        else k (match findHonestPrincipal P dst.principals hdr.ikAPk with
          | some _ => KeyIndResponse.acceptFreshResp
          | none => KeyIndResponse.drKeyResp drKey) { base := stFinal, prfCache := prfCache' })]
      refine evalDistEq_bind_right_of_mem_support _ fun dkRand _ => ?_
      dsimp only
      rw [hRealDeadEq prfMap randMap drKey dkRand, hAlivePost]
      simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    refine hLhsClean.trans ?_
    cases hTag : tag? with
    | none =>
      have hTagsNone : prfTags' = dst.prfTags := by simp [prfTags', hTag]
      have hDrNone : ∀ prfMap, detKeyReal = (match (generalizing := false) tag? with
          | some t => lookupKey prfMap t | none => detKeyReal) := by
        intro _; simp [hTag]
      cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk <;>
        (simp only [bind_assoc, pure_bind, hDeadBase0, hAlivePost,
          Bool.false_eq_true, ↓reduceIte, fill];
         rw [hTagsNone];
         refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ => ?_;
         have hPK : prfKnown secb dstBase = prfKnown secb dst := rfl;
         simpa only [dstBase, hTagsNone, hPK] using
           hRandStep dst.exposed detKeyReal prfMap _ (hDrNone prfMap) prfMap
             (fun _ => rfl) (fun _ => rfl))
    | some t =>
      have hTagsSome : prfTags' = addTag dst.prfTags t := by simp [prfTags', hTag]
      have hDrSome : ∀ prfMap, lookupKey prfMap t = (match (generalizing := false) tag? with
          | some t => lookupKey prfMap t | none => detKeyReal) := by
        intro _; simp [hTag]
      by_cases htMem : t ∈ dst.prfTags
      · have hAddEq : prfTags' = dst.prfTags := by rw [hTagsSome]; unfold addTag; simp [htMem]
        cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk with
        | some _ =>
          simp only [pure_bind, hDeadBase0, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill, bind_assoc]
          rw [hAddEq]
          refine evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_
          rw [evalPrfCache_of_mem_fillList hPrf htMem]
          simp only [pure_bind]
          have hPK : prfKnown secb dstBase = prfKnown secb dst := rfl
          simpa only [dstBase, hAddEq, hPK] using
            hRandStep dst.exposed (lookupKey prfMap t) prfMap .acceptFreshResp (hDrSome prfMap)
              prfMap (fun _ => rfl) (fun _ => rfl)
        | none =>
          simp only [bind_assoc, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true,
            ↓reduceIte, fill]
          have hNotTstVal : dst.tested.find? (fun p => p.1 == t) = none :=
            hNotTst t hTag hFP hAlivePost
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_).trans
            ((fillList_expose_existing_tag secb dst hInv.prfTags_nodup htMem hNotTstVal
              (fun dk prfMap =>
                fillList (randKnown secb dst) (ridList rn.2) >>= fun randMap' =>
                  k (.drKeyResp dk)
                    (assembleState secb { dstBase with exposed := dst.exposed } prfMap randMap'))).trans ?_)
          · rw [evalPrfCache_of_mem_fillList hPrf htMem]
            simp only [pure_bind]
            simpa only [hRandKnownSame dst.exposed] using
              hRandStep dst.exposed (lookupKey prfMap t) prfMap
                (.drKeyResp (lookupKey prfMap t)) (hDrSome prfMap) prfMap
                (fun _ => rfl) (fun _ => rfl)
          · refine evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_
            have hPK : prfKnown secb { dstBase with exposed := resE.2 } =
                prfKnown secb { dst with exposed := resE.2 } := rfl
            have hRKS := hRandKnownSame resE.2
            dsimp only [dstBase] at hPK hRKS ⊢
            rw [hPK, hRKS, hAddEq]
            rfl
      · have hAddEq : prfTags' = t :: dst.prfTags := by rw [hTagsSome]; unfold addTag; simp [htMem]
        cases hFP : findHonestPrincipal P dst.principals hdr.ikAPk with
        | some _ =>
          simp only [pure_bind, hDeadBase0, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill, bind_assoc]
          have hPK : prfKnown secb dstBase = prfKnown secb dst := rfl
          dsimp only [dstBase] at hPK ⊢
          rw [hPK, hAddEq]
          have hFresh := fillList_cons_fresh (prfKnown secb dst) t dst.prfTags
            (prfKnown_find?_of_not_mem hInv secb htMem)
          have hFreshBind := hFresh.bind_left (fun prfMap' =>
            fillList (randKnown secb dstBase) (ridList rn.2) >>= fun randMap' =>
              k .acceptFreshResp (assembleState secb dstBase prfMap' randMap'))
          simp only [bind_assoc, pure_bind] at hFreshBind
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_).trans hFreshBind.symm
          rw [evalPrfCache_of_not_mem_fillList hPrf htMem]
          simp only [bind_assoc, pure_bind]
          refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
          simpa only [dstBase, hAddEq, hPK] using
            hRandStep dst.exposed dk ((t, dk) :: prfMap) .acceptFreshResp
              (by rw [← hDrSome, lookupKey_cons_self]) prfMap
              (fun randMap => (map_assembleInit_cons_prf hInv htMem dk prfMap randMap).symm)
              (fun randMap => (map_assembleResp_cons_prf hInv htMem dk prfMap randMap).symm)
        | none =>
          simp only [bind_assoc, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true,
            ↓reduceIte, fill]
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf => ?_).trans
            ((fillList_expose_fresh_tag secb dst hInv htMem
              (fun dk prfMap' =>
                fillList (randKnown secb dst) (ridList rn.2) >>= fun randMap' =>
                  k (.drKeyResp dk)
                    (assembleState secb { dstBase with exposed := dst.exposed } prfMap' randMap'))).trans ?_)
          · rw [evalPrfCache_of_not_mem_fillList hPrf htMem]
            simp only [bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
            simpa only [hRandKnownSame dst.exposed] using
              hRandStep dst.exposed dk ((t, dk) :: prfMap) (.drKeyResp dk)
                (by rw [← hDrSome, lookupKey_cons_self]) prfMap
                (fun randMap => (map_assembleInit_cons_prf hInv htMem dk prfMap randMap).symm)
                (fun randMap => (map_assembleResp_cons_prf hInv htMem dk prfMap randMap).symm)
          · refine evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_
            have hPK : prfKnown secb { dstBase with exposed := resE.2 } =
                prfKnown secb { dst with exposed := resE.2 } := rfl
            have hRKS := hRandKnownSame resE.2
            dsimp only [dstBase] at hPK hRKS ⊢
            rw [hPK, hRKS, hAddEq]
            rfl

/-! ## 4. Single-step commutation `fill_step_commute` -/

private theorem fill_commute_initiate {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false)
    (secb : Bool) (dst : DefState S) (hInv : DefInv S P tbl dst)
    (hAlive : isDeadDef P tbl dst = false)
    (sid : SessionId S) (u : Fin S.N_id) (sSlot : Fin S.N_send_tot)
    (hSlot : sendSlotIdx sid = some sSlot) (bundle : PreKeyBundleInput)
    (hInvFromDef : ∀ {p : KeyIndResponse × DefState S},
      p ∈ support ((hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst) → DefInv S P tbl p.2)
    (k : KeyIndResponse → HndlPrfState S → ProbComp (Option Bool)) :
    (fill secb dst >>= fun pst =>
      (hndlPrfHybridInitiate S P (S.N_spk_tot * S.N_send_tot) tbl sid u sSlot bundle).run pst >>=
        fun (out, pst') => if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
    ((hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst >>= fun (out, dst') =>
      if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) := by
  let _ := hSlot
  have hUnfoldLhs : ∀ prfMap randMap,
      (hndlPrfHybridInitiate S P (S.N_spk_tot * S.N_send_tot) tbl sid u sSlot bundle).run
        (assembleState secb dst prfMap randMap) =
      (if dst.sessions.any (fun e => e.sid == sid) then
         pure (.noneResp, assembleState secb dst prfMap randMap)
       else
         match dst.principals.find? (fun (idx, _) => idx == u.val) with
         | none => pure (.noneResp, assembleState secb dst prfMap randMap)
         | some (_, uEntry) =>
           if !koskBundleOk P dst.principals dst.spkBundles dst.opkEntries dst.advKeys bundle then
             pure (.noneResp, assembleState secb dst prfMap randMap)
           else if !(P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                     P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
             pure (.noneResp, assembleState secb dst prfMap randMap)
           else
             let dhPfx := buildDhPrefix (P.x25519 uEntry.secIKA0 bundle.spkB)
               (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
               (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
               (bundle.opkB?.map (fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk))
             match findHonestBundleIdx S dst.spkBundles bundle.pqspkB with
             | some b =>
               let idx := pairFlatIdx S b sSlot
               match P.kemEncaps bundle.pqspkB (tbl.kemCoins idx) with
               | none => pure (.noneResp, assembleState secb dst prfMap randMap)
               | some (_, ct) =>
                 evalPrfCache prfMap (idx.val, dhPfx) >>= fun (drKeyReal, prfCache') =>
                   let hdr : HandshakeHdr := {
                     ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                     spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                     pqspkId := bundle.pqspkId, kemCt := ct }
                   let honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
                   let (spkHon, opkHon, pqspkHon) :=
                     checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle
                   let realSess0 : KeyIndInitiatorEntry S := {
                     sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                     peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                     peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                     pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot,
                     fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal,
                     hdr := hdr, tested := false }
                   (match keyIndPartnerRandKey? P (assembleState secb dst prfMap randMap).base.respSessions realSess0 with
                    | some dk => pure dk
                    | none => sampleDRKey96) >>= fun drKeyRand =>
                     let pst' : HndlPrfState S := {
                       base := { (assembleState secb dst prfMap randMap).base with
                         sessions := { realSess0 with drKeyRand := drKeyRand } ::
                           (assembleState secb dst prfMap randMap).base.sessions }
                       prfCache := prfCache' }
                     let out := match findHonestPrincipal P dst.principals bundle.ikB with
                       | some _ => KeyIndResponse.hdrResp hdr
                       | none => KeyIndResponse.initUnfreshResp drKeyReal hdr
                     pure (out, pst')
             | none =>
               sampleCoins32 >>= fun kemCoins =>
                 match P.kemEncaps bundle.pqspkB kemCoins with
                 | none => pure (.noneResp, assembleState secb dst prfMap randMap)
                 | some (ss0, ct) =>
                   let drKeyReal := P.hkdfDerive96 (dhPfx ++ ss0)
                   let hdr : HandshakeHdr := {
                     ikAPk := uEntry.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                     spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                     pqspkId := bundle.pqspkId, kemCt := ct }
                   let honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
                   let (spkHon, opkHon, pqspkHon) :=
                     checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle
                   let realSess0 : KeyIndInitiatorEntry S := {
                     sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                     peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                     peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                     pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot,
                     fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal,
                     hdr := hdr, tested := false }
                   (match keyIndPartnerRandKey? P (assembleState secb dst prfMap randMap).base.respSessions realSess0 with
                    | some dk => pure dk
                    | none => sampleDRKey96) >>= fun drKeyRand =>
                     let pst' : HndlPrfState S := {
                       base := { (assembleState secb dst prfMap randMap).base with
                         sessions := { realSess0 with drKeyRand := drKeyRand } ::
                           (assembleState secb dst prfMap randMap).base.sessions }
                       prfCache := prfMap }
                     let out := match findHonestPrincipal P dst.principals bundle.ikB with
                       | some _ => KeyIndResponse.hdrResp hdr
                       | none => KeyIndResponse.initUnfreshResp drKeyReal hdr
                     pure (out, pst')) := by
    intro prfMap randMap
    unfold hndlPrfHybridInitiate
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hAnyEq : ((assembleState secb dst prfMap randMap).base.sessions.any fun e => e.sid == sid) =
        (dst.sessions.any fun e => e.sid == sid) := by
      unfold assembleState; simp only [List.any_map]; rfl
    rw [hAnyEq]
    cases dst.sessions.any (fun e => e.sid == sid)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [assembleState]
      cases dst.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [StateT.run_pure]
      | some uP =>
        dsimp only
        rcases Bool.eq_false_or_eq_true (koskBundleOk P dst.principals dst.spkBundles dst.opkEntries dst.advKeys bundle) with hK | hK
        · simp only [hK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases Bool.eq_false_or_eq_true (P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                 P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig) with hS | hS
          · simp only [hS, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases findHonestBundleIdx S dst.spkBundles bundle.pqspkB with
            | some b =>
              dsimp only
              cases P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S b sSlot)) with
              | none => simp only [StateT.run_pure]
              | some res =>
                have hlt : (pairFlatIdx S b sSlot).val < S.N_spk_tot * S.N_send_tot :=
                  (pairFlatIdx S b sSlot).isLt
                simp only [hlt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
                  bind_assoc, pure_bind]
                congr 1; funext resP
                let realSess0 : KeyIndInitiatorEntry S := {
                  sid := sid, honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB,
                  peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                  peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                  spkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).1,
                  opkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.1,
                  pqspkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2,
                  ekASk := tbl.ekSks sSlot,
                  fresh := (isHonestUncorruptedPeer P dst.principals bundle.ikB).isSome,
                  drKeyReal := resP.1, drKeyRand := resP.1,
                  hdr := {
                    ikAPk := uP.2.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                    spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                    pqspkId := bundle.pqspkId, kemCt := res.2 },
                  tested := false }
                rcases Option.eq_none_or_eq_some
                    (keyIndPartnerRandKey? P (dst.respSessions.map (assembleResp prfMap randMap)) realSess0) with
                    hRK | ⟨dk, hRK⟩
                · simp only [realSess0] at hRK
                  rw [hRK]
                  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                    bind_assoc, pure_bind]
                  congr 1; funext drKeyRand
                  cases findHonestPrincipal P dst.principals bundle.ikB <;> simp only [StateT.run_pure]
                · simp only [realSess0] at hRK
                  rw [hRK]
                  simp only [StateT.run_bind, StateT.run_set, pure_bind]
                  cases findHonestPrincipal P dst.principals bundle.ikB <;> simp only [StateT.run_pure]
            | none =>
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
              congr 1; funext kemCoins
              cases P.kemEncaps bundle.pqspkB kemCoins with
              | none => simp only [StateT.run_pure]
              | some res =>
                dsimp only
                let dhPfx := buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                  (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                  (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                  (bundle.opkB?.map (fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk))
                let drKeyReal := P.hkdfDerive96 (dhPfx ++ res.1)
                let realSess0 : KeyIndInitiatorEntry S := {
                  sid := sid, honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB,
                  peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                  peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                  spkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).1,
                  opkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.1,
                  pqspkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2,
                  ekASk := tbl.ekSks sSlot,
                  fresh := (isHonestUncorruptedPeer P dst.principals bundle.ikB).isSome,
                  drKeyReal := drKeyReal, drKeyRand := drKeyReal,
                  hdr := {
                    ikAPk := uP.2.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                    spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                    pqspkId := bundle.pqspkId, kemCt := res.2 },
                  tested := false }
                rcases Option.eq_none_or_eq_some
                    (keyIndPartnerRandKey? P (dst.respSessions.map (assembleResp prfMap randMap)) realSess0) with
                    hRK | ⟨dk, hRK⟩
                · simp only [realSess0, drKeyReal, dhPfx] at hRK
                  rw [hRK]
                  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                    bind_assoc, pure_bind]
                  congr 1; funext drKeyRand
                  cases findHonestPrincipal P dst.principals bundle.ikB <;> simp only [StateT.run_pure]
                · simp only [realSess0, drKeyReal, dhPfx] at hRK
                  rw [hRK]
                  simp only [StateT.run_bind, StateT.run_set, pure_bind]
                  cases findHonestPrincipal P dst.principals bundle.ikB <;> simp only [StateT.run_pure]
          · simp only [hS, Bool.not_false, ↓reduceIte, StateT.run_pure]
        · simp only [hK, Bool.not_false, ↓reduceIte, StateT.run_pure]
    · simp only [↓reduceIte, StateT.run_pure]
  -- Early-return helper when both sides return `(.noneResp, unchanged)`
  have hNoneRet : (fill secb dst >>= fun pst =>
      if isDeadReal P tbl pst.base then pure none else k .noneResp pst) =ᵈ
      (if isDeadDef P tbl dst then pure none else fill secb dst >>= k .noneResp) := by
    rw [hAlive]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold fill; simp only [bind_assoc, pure_bind]
    refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
      evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
    rw [isDeadReal_assemble, hAlive]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  -- Step through the deterministic guards shared by both sides
  cases hAny : dst.sessions.any (fun e => e.sid == sid)
  · cases hP : dst.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      have hR : (hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst = pure (.noneResp, dst) := by
        unfold hndlDeferredInitiate; simp [hP]
      rw [hR, pure_bind]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      rw [hUnfoldLhs]; simp [hAny, hP]
    | some uP =>
      cases hKosk : koskBundleOk P dst.principals dst.spkBundles dst.opkEntries dst.advKeys bundle
      · have hR : (hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst = pure (.noneResp, dst) := by
          unfold hndlDeferredInitiate; simp [hP, hKosk]
        rw [hR, pure_bind]
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
        unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
        rw [hUnfoldLhs]; simp [hAny, hP, hKosk]
      · cases hSig : (P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · have hR : (hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst = pure (.noneResp, dst) := by
            unfold hndlDeferredInitiate
            simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
              hAny, Bool.false_eq_true, ↓reduceIte, hP, hKosk, Bool.not_true, hSig, Bool.not_false]
          rw [hR, pure_bind]
          refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
          unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          rw [hUnfoldLhs]
          simp only [hAny, Bool.false_eq_true, ↓reduceIte, hP, hKosk, Bool.not_true, hSig,
            Bool.not_false, pure_bind]
          rfl
        · have hSigT : (P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
              P.sigVerify (resolveSigPk P dst.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig) = true := hSig
          cases hHon : findHonestBundleIdx S dst.spkBundles bundle.pqspkB with
          | some bIdx =>
            cases hEnc : P.kemEncaps bundle.pqspkB (tbl.kemCoins (pairFlatIdx S bIdx sSlot)) with
            | none =>
              have hR : (hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst = pure (.noneResp, dst) := by
                unfold hndlDeferredInitiate; simp [hP, hKosk, hHon, hEnc]
              rw [hR, pure_bind]
              refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
              unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
              rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
              rw [hUnfoldLhs]; simp [hAny, hP, hKosk, hSigT, hHon, hEnc]
            | some res =>
              let dhPfx := buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                (bundle.opkB?.map (fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk))
              let tNew : Tag := ((pairFlatIdx S bIdx sSlot).val, dhPfx)
              have hTail := fill_commute_initiate_tail P tbl secb dst hInv
                sid sSlot bundle uP.2 default (some tNew) res.2
                (fun t hEq hFP hAlivePost => by
                  have htEq : tNew = t := Option.some.inj hEq
                  subst htEq
                  obtain ⟨resE0, hResE0⟩ := support_evalPrfCache_nonempty dst.exposed tNew
                  let hdr0 : HandshakeHdr := {
                    ikAPk := uP.2.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                    spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                    pqspkId := bundle.pqspkId, kemCt := res.2 }
                  let sess0 : DefInitEntry S := {
                    sid := sid, honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB,
                    peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                    spkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).1,
                    opkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.1,
                    pqspkHonest := (checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle).2.2,
                    ekASk := tbl.ekSks sSlot,
                    fresh := (isHonestUncorruptedPeer P dst.principals bundle.ikB).isSome,
                    detKeyReal := default, tag? := some tNew, randId := 0,
                    hdr := hdr0, tested := false, revealed := false }
                  let rn0 := match dst.respSessions.find? (fun r => defPartner P sess0 r) with
                    | some r => (r.randId, dst.nextRid)
                    | none => (dst.nextRid, dst.nextRid + 1)
                  have hInv0 : DefInv S P tbl { dst with
                      sessions := { sess0 with randId := rn0.1 } :: dst.sessions
                      nextRid  := rn0.2
                      prfTags  := addTag dst.prfTags tNew
                      exposed  := resE0.2 } := by
                    refine hInvFromDef (p := (.initUnfreshResp resE0.1 hdr0, _)) ?_
                    unfold hndlDeferredInitiate
                    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
                      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                      hAny, Bool.false_eq_true, ↓reduceIte, hP, hKosk, Bool.not_true, hSigT,
                      hHon, hEnc, hFP, mem_support_bind_iff, mem_support_pure_iff]
                    refine ⟨resE0, hResE0, ?_⟩
                    cases hFR : dst.respSessions.find? (fun r => defPartner P sess0 r) with
                    | none =>
                      dsimp only [hdr0, sess0, rn0, tNew, dhPfx] at hFR ⊢
                      rw [hFR]
                    | some r0 =>
                      dsimp only [hdr0, sess0, rn0, tNew, dhPfx] at hFR ⊢
                      rw [hFR]
                  have hExpSome0 : (resE0.2.find? (fun p => p.1 == tNew)).isSome = true := by
                    unfold evalPrfCache at hResE0
                    cases hF : dst.exposed.find? (fun p => p.1 == tNew) with
                    | some p => simp only [hF, mem_support_pure_iff] at hResE0; rw [hResE0]; simp [hF]
                    | none =>
                      simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at hResE0
                      rcases hResE0 with ⟨dk, _, hEq'⟩; rw [hEq']; simp
                  exact tested_find?_none_of_alive_expose hWf hVal hNoPk hInv0 hAlivePost hExpSome0) k
              refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hTail.trans ?_)
              · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                rw [hUnfoldLhs]
                simp only [hAny, Bool.false_eq_true, ↓reduceIte, hP, hKosk, Bool.not_true, hSigT,
                  hHon, hEnc, bind_assoc, pure_bind]
                rfl
              · unfold hndlDeferredInitiate
                simp only [StateT.run_bind, StateT.run_get, 
                  pure_bind,
                  hAny, Bool.false_eq_true, ↓reduceIte, hP, hKosk, Bool.not_true, hSigT, hHon, hEnc]
                cases hFP : findHonestPrincipal P dst.principals bundle.ikB with
                | some _ =>
                  simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
                    checkBundleProvenance, hFP]
                  rfl
                | none =>
                  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                    StateT.run_pure, bind_assoc, pure_bind, checkBundleProvenance, hFP]
                  refine evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_
                  rcases resE with ⟨dkOut, exposed'⟩
                  rfl
          | none =>
            have hSwapLhs :
                (fill secb dst >>= fun pst =>
                  (hndlPrfHybridInitiate S P (S.N_spk_tot * S.N_send_tot) tbl sid u sSlot bundle).run pst >>=
                    fun (out, pst') => if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
                (sampleCoins32 >>= fun kemCoins =>
                  fill secb dst >>= fun pst =>
                    match P.kemEncaps bundle.pqspkB kemCoins with
                    | none => if isDeadReal P tbl pst.base then pure none else k .noneResp pst
                    | some (ss0, ct) =>
                      let dhPfx := buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                        (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                        (bundle.opkB?.map (fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk))
                      let drKeyReal := P.hkdfDerive96 (dhPfx ++ ss0)
                      let hdr : HandshakeHdr := {
                        ikAPk := uP.2.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                        spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                        pqspkId := bundle.pqspkId, kemCt := ct }
                      let honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
                      let (spkHon, opkHon, pqspkHon) :=
                        checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle
                      let realSess0 : KeyIndInitiatorEntry S := {
                        sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                        peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                        peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                        pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot,
                        fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal,
                        hdr := hdr, tested := false }
                      (match keyIndPartnerRandKey? P pst.base.respSessions realSess0 with
                       | some dk => pure dk
                       | none => sampleDRKey96) >>= fun drKeyRand =>
                        let pst' : HndlPrfState S := {
                          base := { pst.base with
                            sessions := { realSess0 with drKeyRand := drKeyRand } :: pst.base.sessions }
                          prfCache := pst.prfCache }
                        let out := match findHonestPrincipal P dst.principals bundle.ikB with
                          | some _ => KeyIndResponse.hdrResp hdr
                          | none => KeyIndResponse.initUnfreshResp drKeyReal hdr
                        if isDeadReal P tbl pst'.base then pure none else k out pst') := by
              refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans
                (evalDistEq_bind_bind_swap (fill secb dst) sampleCoins32 _)
              unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
              rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
              rw [hUnfoldLhs]
              simp only [hAny, Bool.false_eq_true, ↓reduceIte, hP, hKosk, Bool.not_true, hSigT,
                hHon, bind_assoc]
              refine evalDistEq_bind_right_of_mem_support _ fun kemCoins _ => ?_
              cases P.kemEncaps bundle.pqspkB kemCoins <;> simp only [bind_assoc, pure_bind] <;> rfl
            have hUnfoldRhs :
                ((hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst >>= fun (out, dst') =>
                  if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) =
                (sampleCoins32 >>= fun kemCoins =>
                  match P.kemEncaps bundle.pqspkB kemCoins with
                  | none => if isDeadDef P tbl dst then pure none else fill secb dst >>= k .noneResp
                  | some (ss0, ct) =>
                    let dhPfx := buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                      (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                      (bundle.opkB?.map (fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk))
                    let detKeyReal := P.hkdfDerive96 (dhPfx ++ ss0)
                    let hdr : HandshakeHdr := {
                      ikAPk := uP.2.ikAPk, ekAPk := P.x25519Base (tbl.ekSks sSlot),
                      spkId := bundle.spkId, opkId? := bundle.opkB?.map Prod.fst,
                      pqspkId := bundle.pqspkId, kemCt := ct }
                    let honestPeer := isHonestUncorruptedPeer P dst.principals bundle.ikB
                    let (spkHon, opkHon, pqspkHon) :=
                      checkBundleProvenance P dst.principals dst.spkBundles dst.opkEntries bundle
                    let sess0 : DefInitEntry S := {
                      sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
                      peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
                      peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
                      pqspkHonest := pqspkHon, ekASk := tbl.ekSks sSlot,
                      fresh := honestPeer.isSome, detKeyReal := detKeyReal, tag? := none,
                      randId := 0, hdr := hdr, tested := false, revealed := false }
                    let rn := match dst.respSessions.find? (fun r => defPartner P sess0 r) with
                      | some r => (r.randId, dst.nextRid)
                      | none => (dst.nextRid, dst.nextRid + 1)
                    let dst' : DefState S := { dst with
                      sessions := { sess0 with randId := rn.1 } :: dst.sessions
                      nextRid  := rn.2 }
                    let out := match findHonestPrincipal P dst.principals bundle.ikB with
                      | some _ => KeyIndResponse.hdrResp hdr
                      | none => KeyIndResponse.initUnfreshResp detKeyReal hdr
                    if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) := by
              unfold hndlDeferredInitiate
              simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
                bind_assoc, pure_bind, hAny, Bool.false_eq_true, ↓reduceIte, hP, hKosk,
                Bool.not_true, hSigT, hHon]
              congr 1; funext kemCoins
              cases P.kemEncaps bundle.pqspkB kemCoins with
              | none => simp only [StateT.run_pure, pure_bind]
              | some res =>
                cases findHonestPrincipal P dst.principals bundle.ikB <;>
                  (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind];
                   rfl)
            rw [hUnfoldRhs]
            refine hSwapLhs.trans (evalDistEq_bind_right_of_mem_support _ fun kemCoins _ => ?_)
            cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
            | none => exact hNoneRet
            | some res =>
              let dhPfx := buildDhPrefix (P.x25519 uP.2.secIKA0 bundle.spkB)
                (P.x25519 (tbl.ekSks sSlot) bundle.ikB)
                (P.x25519 (tbl.ekSks sSlot) bundle.spkB)
                (bundle.opkB?.map (fun (_, opkPk) => P.x25519 (tbl.ekSks sSlot) opkPk))
              have hTail := fill_commute_initiate_tail P tbl secb dst hInv
                sid sSlot bundle uP.2 (P.hkdfDerive96 (dhPfx ++ res.1)) none res.2
                (fun _ h => by cases h) k
              cases hFP : findHonestPrincipal P dst.principals bundle.ikB <;>
                simpa only [hFP, pure_bind] using hTail
  · have hR : (hndlDeferredInitiate S P tbl sid u sSlot bundle).run dst = pure (.noneResp, dst) := by
      unfold hndlDeferredInitiate
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hAny, ↓reduceIte]
    rw [hR, pure_bind]
    refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
    unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
    rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
    rw [hUnfoldLhs]; simp [hAny]

/-- `testSession` commutation for an initiator session `e ∈ dst.sessions` (when `isDefTestable = true`). -/
private theorem fill_commute_test_init {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false) (hNoCt : hasCtCollision P tbl = false)
    (secb : Bool) (dst : DefState S) (hInv : DefInv S P tbl dst)
    (hAlive : isDeadDef P tbl dst = false)
    (sid : SessionId S) (e : DefInitEntry S)
    (hFindE : dst.sessions.find? (fun x => x.sid == sid) = some e)
    (hInvPost : ∀ tested',
      (match e.tag? with
       | some t => ∃ dkOut, (dkOut, tested') ∈ support (evalPrfCache dst.tested t)
       | none => tested' = dst.tested) →
      DefInv S P tbl { dst with
        sessions := dst.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s)
        tested   := tested' })
    (k : KeyIndResponse → HndlPrfState S → ProbComp (Option Bool)) :
    let sessions' := dst.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s)
    (fill secb dst >>= fun pst =>
      let pst' : HndlPrfState S := { pst with
        base := { pst.base with
          sessions := pst.base.sessions.map (fun s =>
            if s.sid == sid then { s with tested := true } else s) } }
      let dkOut := if secb then
          (match e.tag? with | some t => lookupKey pst.prfCache t | none => e.detKeyReal)
        else
          (match pst.base.sessions.find? (fun x => x.sid == sid) with
           | some s => s.drKeyRand | none => default)
      if isDeadReal P tbl pst'.base then pure none else k (.drKeyResp dkOut) pst') =ᵈ
    ((match e.tag? with
      | some t => evalPrfCache dst.tested t
      | none => pure (e.detKeyReal, dst.tested)) >>= fun (dkOut, tested') =>
        let dst' : DefState S := { dst with sessions := sessions', tested := tested' }
        if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k (.drKeyResp dkOut)) := by
  dsimp only
  set sessions' := dst.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s)
  let dstBase : DefState S := { dst with sessions := sessions' }
  have heMem := List.mem_of_find?_eq_some hFindE
  have heSid : e.sid = sid := by simpa using List.find?_some hFindE
  have hMapEq : ∀ prfMap randMap,
      (dst.sessions.map (assembleInit prfMap randMap)).map
        (fun s => if s.sid == sid then { s with tested := true } else s) =
      sessions'.map (assembleInit prfMap randMap) := by
    intro prfMap randMap
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply]
    by_cases h : (s.sid == sid) = true <;> simp [h, assembleInit]
  have hDeadIndep : ∀ tested',
      isDeadDef P tbl { dst with sessions := sessions', tested := tested' } = isDeadDef P tbl dstBase := fun _ => rfl
  by_cases hDeadPost : isDeadDef P tbl dstBase = true
  · have hLhs :
        (fill secb dst >>= fun pst =>
          let pst' : HndlPrfState S := { pst with
            base := { pst.base with
              sessions := pst.base.sessions.map (fun s =>
                if s.sid == sid then { s with tested := true } else s) } }
          let dkOut := if secb then
              (match e.tag? with | some t => lookupKey pst.prfCache t | none => e.detKeyReal)
            else
              (match pst.base.sessions.find? (fun x => x.sid == sid) with
               | some s => s.drKeyRand | none => default)
          if isDeadReal P tbl pst'.base then pure none else k (.drKeyResp dkOut) pst') =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      unfold fill; simp only [bind_assoc, pure_bind]
      refine (evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_).trans
        ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_const _ (pure none)).trans (evalDistEq_bind_const _ (pure none)))
      have hBaseEq :
          ({ (assembleState secb dst prfMap randMap).base with
             sessions := (assembleState secb dst prfMap randMap).base.sessions.map
               (fun s => if s.sid == sid then { s with tested := true } else s) } : KeyIndState S) =
          (assembleState secb dstBase prfMap randMap).base := by
        unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
      rw [hBaseEq, isDeadReal_assemble, hDeadPost]; simp only [↓reduceIte]; rfl
    have hRhs :
        ((match e.tag? with
          | some t => evalPrfCache dst.tested t
          | none => pure (e.detKeyReal, dst.tested)) >>= fun (dkOut, tested') =>
            if isDeadDef P tbl { dst with sessions := sessions', tested := tested' } then pure none
            else fill secb { dst with sessions := sessions', tested := tested' } >>= k (.drKeyResp dkOut)) =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      refine (evalDistEq_bind_right_of_mem_support _ fun resT _ => ?_).trans
        (evalDistEq_bind_const _ (pure none))
      rcases resT with ⟨dkOut, tested'⟩
      dsimp only
      rw [hDeadIndep, hDeadPost]; simp only [↓reduceIte]; rfl
    exact hLhs.trans hRhs.symm
  · have hAlivePost : isDeadDef P tbl dstBase = false := Bool.eq_false_iff.mpr hDeadPost
    -- From `hAlivePost = false` and `e` now marked `tested = true`, we have `e.pqspkHonest = true`,
    -- hence `e.tag? = some t`!
    have hePq : e.pqspkHonest = true := by
      cases hPq : e.pqspkHonest
      · exfalso
        unfold isDeadDef dstBase sessions' at hAlivePost
        simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true'] at hAlivePost
        have hMem' : { e with tested := true } ∈
            dst.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) := by
          refine List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
        exact hAlivePost.1 { e with tested := true } hMem' ⟨rfl, Or.inl (Or.inl (Or.inr hPq))⟩
      · rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hSPq⟩ := hInv.init_wf e heMem
    obtain ⟨_, _, _, _, _, _, hTagIsSome⟩ := hSPq hePq
    cases hET : e.tag? with
    | none => simp [hET] at hTagIsSome
    | some t =>
      have htMem : t ∈ dst.prfTags := hInv.init_tag_mem e heMem t hET
      -- `t ∉ dst.exposed` via `exposed_find?_none_of_alive_test` on post-state!
      obtain ⟨resT0, hResT0⟩ := support_evalPrfCache_nonempty dst.tested t
      have hInv0 := hInvPost resT0.2 (by simpa [hET] using ⟨resT0.1, hResT0⟩)
      have hTstSome0 : (resT0.2.find? (fun p => p.1 == t)).isSome = true := by
        unfold evalPrfCache at hResT0
        cases hF : dst.tested.find? (fun p => p.1 == t) with
        | some p => simp only [hF, mem_support_pure_iff] at hResT0; rw [hResT0]; simp [hF]
        | none =>
          simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at hResT0
          rcases hResT0 with ⟨dk, _, hEq⟩; rw [hEq]; simp
      have hExpNone : dst.exposed.find? (fun p => p.1 == t) = none :=
        exposed_find?_none_of_alive_test hWf hVal hNoPk hInv0 hAlivePost hTstSome0
      -- Simplify LHS (drop dead check and resolve `find?` on `sessions`)
      have hLhsClean :
          (fill secb dst >>= fun pst =>
            let pst' : HndlPrfState S := { pst with
              base := { pst.base with
                sessions := pst.base.sessions.map (fun s =>
                  if s.sid == sid then { s with tested := true } else s) } }
            let dkOut := if secb then lookupKey pst.prfCache t
              else (match pst.base.sessions.find? (fun x => x.sid == sid) with
                    | some s => s.drKeyRand | none => default)
            if isDeadReal P tbl pst'.base then pure none else k (.drKeyResp dkOut) pst') =ᵈ
          (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
            fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
              k (.drKeyResp (if secb then lookupKey prfMap t else lookupKey randMap e.randId))
                (assembleState secb dstBase prfMap randMap)) := by
        unfold fill; simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
        have hStEq :
            ({ (assembleState secb dst prfMap randMap) with
               base := { (assembleState secb dst prfMap randMap).base with
                 sessions := (assembleState secb dst prfMap randMap).base.sessions.map
                   (fun s => if s.sid == sid then { s with tested := true } else s) } } : HndlPrfState S) =
            assembleState secb dstBase prfMap randMap := by
          unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
        have hBaseEq :
            ({ (assembleState secb dst prfMap randMap).base with
               sessions := (assembleState secb dst prfMap randMap).base.sessions.map
                 (fun s => if s.sid == sid then { s with tested := true } else s) } : KeyIndState S) =
            (assembleState secb dstBase prfMap randMap).base := by
          unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
        rw [hStEq, hBaseEq, isDeadReal_assemble, hAlivePost]
        simp only [Bool.false_eq_true, ↓reduceIte, assembleState]
        rw [find?_map_assembleInit, hFindE]
        simp only [Option.map_some, assembleInit]
        rfl
      refine hLhsClean.trans ?_
      -- Now split on `secb` and `dst.tested.find? t`!
      cases hFindT : dst.tested.find? (fun p => p.1 == t) with
      | some pt =>
        have hptKey : pt.1 = t := by simpa using List.find?_some hFindT
        have hFindT' : dst.tested.find? (fun p => p.1 == t) = some (t, pt.2) := by
          rw [hFindT, ← hptKey]
        unfold evalPrfCache
        simp only [hFindT, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill,
          bind_assoc]
        cases secb with
        | true =>
          have hKnown : (prfKnown true dst).find? (fun p => p.1 == t) = some (t, pt.2) := by
            simp only [prfKnown, ↓reduceIte, List.find?_append, hExpNone, Option.none_or, hFindT']
          have hPK : prfKnown true dstBase = prfKnown true dst := rfl
          have hRK : randKnown true dstBase = randKnown true dst := rfl
          rw [hPK, hRK]
          refine evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf =>
            evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
          rw [lookupKey_of_find?_some (fillList_find?_of_known hPrf htMem hKnown)]
          rfl
        | false =>
          -- Some session `x` with `x.tested = true` and `x.tag? = some t` already exists.
          -- Since `e.tested = false` (Wait: even if `e.tested` were true, `randKnownFalse` still maps `e.randId ↦ pt.2`!).
          have hRKFind : (randKnownFalse dst).find? (fun p => p.1 == e.randId) = some (e.randId, pt.2) := by
            have hptMem := List.mem_of_find?_eq_some hFindT
            rcases hInv.tested_src pt hptMem with ⟨s0, hs0, hs0Tag, hs0T⟩ | ⟨r0, hr0, hr0Tag, hr0T⟩
            · rw [hptKey] at hs0Tag
              have hs0Eq := defInv_init_tag_inj hInv hs0 heMem hs0Tag hET
              subst hs0Eq
              exact randKnownFalse_find_of_tested_init hInv heMem hs0T hET hFindT'
            · rw [hptKey] at hr0Tag
              have hPart := defInv_backward_partner_tag hWf hVal hNoPk hInv heMem hr0 hePq hET hr0Tag
              have hRidEq := (hInv.init_resp_rid_iff e heMem r0 hr0).mpr hPart
              rw [hRidEq]
              exact randKnownFalse_find_of_tested_resp hWf hNoPk hNoCt hInv hAlive hr0 hr0T hr0Tag hFindT'
          have hInvSame : DefInv S P tbl dstBase := by
            refine hInvPost dst.tested ?_
            simp only [hET]
            exact ⟨pt.2, by unfold evalPrfCache; simp [hFindT]⟩
          have hRKCongr : fillList (randKnownFalse dstBase) (ridList dst.nextRid) =
              fillList (randKnownFalse dst) (ridList dst.nextRid) := by
            refine fillList_congr_known _ _ (ridList dst.nextRid) fun rid _ => ?_
            by_cases hEqRid : rid = e.randId
            · subst hEqRid
              rw [hRKFind]
              have heMem' : { e with tested := true } ∈ dstBase.sessions :=
                List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
              exact randKnownFalse_find_of_tested_init hInvSame heMem' rfl hET hFindT'
            · -- On `rid ≠ e.randId`, the `filterMap` entry for `e` has key `e.randId ≠ rid`, so unchanged!
              have hInitEq :
                  (dstBase.sessions.filterMap fun s =>
                    if s.tested then
                      match s.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) =
                  (dst.sessions.filterMap fun s =>
                    if s.tested then
                      match s.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) := by
                have hSub : ∀ L : List (DefInitEntry S),
                    (∀ s ∈ L, s.sid = sid → s.randId = e.randId) →
                    ((L.map (fun s => if s.sid == sid then { s with tested := true } else s)).filterMap fun s =>
                      if s.tested then
                        match s.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) =
                    (L.filterMap fun s =>
                      if s.tested then
                        match s.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    have hih := ih (fun s hs => hL s (List.mem_cons_of_mem x hs))
                    simp only [List.map_cons, List.filterMap_cons]
                    by_cases hxSid : x.sid = sid
                    · have hxRid : x.randId = e.randId := hL x List.mem_cons_self hxSid
                      have hBeqSid : (x.sid == sid) = true := beq_iff_eq.mpr hxSid
                      have hBeqRid : (x.randId == rid) = false :=
                        beq_false_of_ne (hxRid.symm ▸ Ne.symm hEqRid)
                      simp only [hBeqSid, ↓reduceIte]
                      cases hxT : x.tested <;> cases hxTag : x.tag? <;>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                      all_goals try exact hih
                      all_goals
                        cases dst.tested.find? (fun p => p.1 == _) <;>
                          simp only [Option.map_none, Option.map_some, List.find?_cons, hBeqRid, hih]
                    · have hBeqSid : (x.sid == sid) = false := beq_false_of_ne hxSid
                      simp only [hBeqSid, Bool.false_eq_true, ↓reduceIte]
                      cases (if x.tested then match x.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                        | none => none
                        else none) with
                      | none => exact hih
                      | some y =>
                        simp only [List.find?_cons]
                        cases (y.1 == rid)
                        · exact hih
                        · rfl
                exact hSub dst.sessions fun s hs hS => by
                  rw [eq_of_mem_nodup_map hInv.sess_nodup hs heMem (hS.trans heSid.symm)]
              unfold randKnownFalse
              dsimp only [dstBase] at hInitEq ⊢
              rw [List.find?_append, List.find?_append]
              congr 1
          have hPK : prfKnown false dstBase = prfKnown false dst := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, randKnown]
          rw [hRKCongr]
          refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
            evalDistEq_bind_right_of_mem_support _ fun randMap hRand => ?_
          have hFindR := fillList_find?_of_known hRand
            ((mem_ridList_iff dst.nextRid e.randId).mpr (hInv.init_rid_lt e heMem)) hRKFind
          rw [lookupKey_of_find?_some hFindR]
      | none =>
        unfold evalPrfCache
        simp only [hFindT, bind_assoc, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true,
          ↓reduceIte, fill]
        cases secb with
        | true =>
          have hKnownNone : (prfKnown true dst).find? (fun p => p.1 == t) = none := by
            simp only [prfKnown, ↓reduceIte, List.find?_append, hExpNone, hFindT, Option.none_or]
          have hUpd := fillList_update_known (prfKnown true dst) dst.prfTags hInv.prfTags_nodup
            t htMem hKnownNone
          have hBind := hUpd.bind_left (fun r : DRKey × List (Tag × DRKey) =>
            fillList [] (ridList dst.nextRid) >>= fun randMap =>
              k (.drKeyResp r.1) (assembleState true dstBase r.2 randMap))
          simp only [bind_assoc, pure_bind] at hBind
          refine hBind.trans ?_
          refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
          have hPKCongr : fillList (prfKnown true { dstBase with tested := (t, dk) :: dst.tested }) dst.prfTags =
              fillList ((t, dk) :: prfKnown true dst) dst.prfTags := by
            refine fillList_congr_known _ _ dst.prfTags fun x _ => ?_
            simp only [prfKnown, dstBase, ↓reduceIte, List.find?_append, List.find?_cons]
            by_cases hxt : t = x
            · subst hxt; simp [hExpNone]
            · simp [beq_false_of_ne hxt]
          have hRK : randKnown true { dstBase with tested := (t, dk) :: dst.tested } = [] := rfl
          dsimp only [dstBase] at hPKCongr hRK ⊢
          rw [hPKCongr, hRK]; rfl
        | false =>
          -- `e.randId` is NOT tested yet in `dst` (neither `e` nor any partnered responder)!
          have hNoTestedRid : (randKnownFalse dst).find? (fun p => p.1 == e.randId) = none := by
            refine randKnownFalse_find_eq_none_of_no_tested ?_ ?_
            · intro s hs hRidEq
              have hsEq := hInv.init_rid_inj s hs e heMem hRidEq
              rw [hsEq]
              cases hT : e.tested
              · rfl
              · exfalso
                have hSome := hInv.init_tested_in e heMem hT t hET
                rw [hFindT] at hSome; simp at hSome
            · intro r hr hRidEq
              have hPart := (hInv.init_resp_rid_iff e heMem r hr).mp hRidEq.symm
              have hRTag : r.tag? = some t :=
                (defInv_forward_partner_tag hWf hNoPk hNoCt hInv heMem hr hePq hPart).symm.trans hET
              cases hT : r.tested
              · rfl
              · exfalso
                have hSome := hInv.resp_tested_in r hr hT t hRTag
                rw [hFindT] at hSome; simp at hSome
          simp only [Bool.false_eq_true, ↓reduceIte, randKnown]
          have hUpd := fillList_update_known (randKnownFalse dst) (ridList dst.nextRid)
            (ridList_nodup dst.nextRid) e.randId
            ((mem_ridList_iff dst.nextRid e.randId).mpr (hInv.init_rid_lt e heMem)) hNoTestedRid
          have hBind : ∀ prfMap,
              (fillList (randKnownFalse dst) (ridList dst.nextRid) >>= fun randMap =>
                k (.drKeyResp (lookupKey randMap e.randId)) (assembleState false dstBase prfMap randMap)) =ᵈ
              (sampleDRKey96 >>= fun dk =>
                fillList ((e.randId, dk) :: randKnownFalse dst) (ridList dst.nextRid) >>= fun randMap =>
                  k (.drKeyResp dk) (assembleState false dstBase prfMap randMap)) := by
            intro prfMap
            have hB := hUpd.bind_left (fun r : DRKey × List (Nat × DRKey) =>
              k (.drKeyResp r.1) (assembleState false dstBase prfMap r.2))
            simpa only [bind_assoc, pure_bind, lookupKey] using hB
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap _ => hBind prfMap).trans
            ((evalDistEq_bind_bind_swap (fillList (prfKnown false dst) dst.prfTags) sampleDRKey96 _).trans
              (evalDistEq_bind_right_of_mem_support _ fun dk hdk => ?_))
          have hInvNew : DefInv S P tbl { dstBase with tested := (t, dk) :: dst.tested } := by
            refine hInvPost ((t, dk) :: dst.tested) ?_
            simp only [hET]
            refine ⟨dk, ?_⟩
            unfold evalPrfCache
            simp only [hFindT, mem_support_bind_iff, mem_support_pure_iff]
            exact ⟨dk, hdk, rfl⟩
          have hRKCongr :
              fillList (randKnownFalse { dstBase with tested := (t, dk) :: dst.tested }) (ridList dst.nextRid) =
              fillList ((e.randId, dk) :: randKnownFalse dst) (ridList dst.nextRid) := by
            refine fillList_congr_known _ _ (ridList dst.nextRid) fun rid _ => ?_
            by_cases hEqRid : rid = e.randId
            · subst hEqRid
              have heMem' : { e with tested := true } ∈ dstBase.sessions :=
                List.mem_map.mpr ⟨e, heMem, by simp [heSid]⟩
              have hFindNew : ((t, dk) :: dst.tested).find? (fun p => p.1 == t) = some (t, dk) := by simp
              rw [randKnownFalse_find_of_tested_init hInvNew heMem' rfl hET hFindNew]
              simp
            · have hBeqRid : (e.randId == rid) = false := beq_false_of_ne (Ne.symm hEqRid)
              rw [List.find?_cons, hBeqRid]
              -- Neither `e` nor the new `(t, dk)` entry changes lookup for `rid ≠ e.randId`!
              have hOtherTst : ∀ s ∈ dst.sessions, s.tested = true → ∀ t', s.tag? = some t' → t ≠ t' := by
                intro s hs hT t' ht' heq
                subst heq
                have hSome := hInv.init_tested_in s hs hT t ht'
                rw [hFindT] at hSome; simp at hSome
              have hOtherRespTst : ∀ r ∈ dst.respSessions, r.tested = true → ∀ t', r.tag? = some t' → t ≠ t' := by
                intro r hr hT t' ht' heq
                subst heq
                have hSome := hInv.resp_tested_in r hr hT t ht'
                rw [hFindT] at hSome; simp at hSome
              have hInitEq :
                  (dstBase.sessions.filterMap fun s =>
                    if s.tested then
                      match s.tag? with
                      | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) =
                  (dst.sessions.filterMap fun s =>
                    if s.tested then
                      match s.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) := by
                have hSub : ∀ L : List (DefInitEntry S),
                    (∀ s ∈ L, s ∈ dst.sessions) →
                    ((L.map (fun s => if s.sid == sid then { s with tested := true } else s)).filterMap fun s =>
                      if s.tested then
                        match s.tag? with
                        | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) =
                    (L.filterMap fun s =>
                      if s.tested then
                        match s.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    have hih := ih (fun s hs => hL s (List.mem_cons_of_mem x hs))
                    have hxMem := hL x List.mem_cons_self
                    simp only [List.map_cons, List.filterMap_cons]
                    by_cases hxSid : x.sid = sid
                    · have hxEq : x = e := eq_of_mem_nodup_map hInv.sess_nodup hxMem heMem (hxSid.trans heSid.symm)
                      rw [hxEq]
                      simp only [heSid, beq_self_eq_true, ↓reduceIte, hET, List.find?_cons,
                        Option.map_some, hBeqRid]
                      cases hT : e.tested
                      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
                      · simp only [↓reduceIte, hFindT, Option.map_none]; exact hih
                    · have hBeqSid : (x.sid == sid) = false := beq_false_of_ne hxSid
                      simp only [hBeqSid, Bool.false_eq_true, ↓reduceIte]
                      cases hxT : x.tested
                      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
                      · simp only [↓reduceIte]
                        cases hxTag : x.tag? with
                        | none => exact hih
                        | some t' =>
                          have hne := hOtherTst x hxMem hxT t' hxTag
                          simp only [List.find?_cons, beq_false_of_ne hne]
                          cases dst.tested.find? (fun p => p.1 == t') with
                          | none => exact hih
                          | some p =>
                            simp only [Option.map_some, List.find?_cons]
                            cases (x.randId == rid)
                            · exact hih
                            · rfl
                exact hSub dst.sessions (fun _ h => h)
              have hRespEq :
                  (dst.respSessions.filterMap fun r =>
                    if r.tested then
                      match r.tag? with
                      | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (r.randId, p.2))
                      | none => none
                    else none) =
                  (dst.respSessions.filterMap fun r =>
                    if r.tested then
                      match r.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (r.randId, p.2))
                      | none => none
                    else none) := by
                have hSub : ∀ L : List (DefRespEntry S), (∀ r ∈ L, r ∈ dst.respSessions) →
                    (L.filterMap fun r =>
                      if r.tested then
                        match r.tag? with
                        | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (r.randId, p.2))
                        | none => none
                      else none) =
                    (L.filterMap fun r =>
                      if r.tested then
                        match r.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (r.randId, p.2))
                        | none => none
                      else none) := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    have hih := ih (fun r hr => hL r (List.mem_cons_of_mem x hr))
                    have hxMem := hL x List.mem_cons_self
                    simp only [List.filterMap_cons]
                    cases hxT : x.tested
                    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
                    · simp only [↓reduceIte]
                      cases hxTag : x.tag? with
                      | none => exact hih
                      | some t' =>
                        have hne := hOtherRespTst x hxMem hxT t' hxTag
                        simp only [List.find?_cons, beq_false_of_ne hne]
                        cases dst.tested.find? (fun p => p.1 == t') with
                        | none => simp only [Option.map_none]; exact hih
                        | some p => simp only [Option.map_some]; exact congrArg _ hih
                exact hSub dst.respSessions (fun _ h => h)
              unfold randKnownFalse
              dsimp only [dstBase] at hInitEq ⊢
              rw [List.find?_append, List.find?_append]
              exact congrArg₂ Option.or hInitEq (congrArg (List.find? _) hRespEq)
          dsimp only [dstBase] at hRKCongr ⊢
          rw [← hRKCongr]; rfl

/-- `testSession` commutation for a responder session `r ∈ dst.respSessions` (when `isDefTestable = true`). -/
private theorem fill_commute_test_resp {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false) (hNoCt : hasCtCollision P tbl = false)
    (secb : Bool) (dst : DefState S) (hInv : DefInv S P tbl dst)
    (hAlive : isDeadDef P tbl dst = false)
    (sid : SessionId S) (r : DefRespEntry S)
    (hFindR : dst.respSessions.find? (fun x => x.sid == sid) = some r)
    (hInvPost : ∀ tested',
      (match r.tag? with
       | some t => ∃ dkOut, (dkOut, tested') ∈ support (evalPrfCache dst.tested t)
       | none => tested' = dst.tested) →
      DefInv S P tbl { dst with
        respSessions := dst.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x)
        tested       := tested' })
    (k : KeyIndResponse → HndlPrfState S → ProbComp (Option Bool)) :
    let resp' := dst.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x)
    (fill secb dst >>= fun pst =>
      let pst' : HndlPrfState S := { pst with
        base := { pst.base with
          respSessions := pst.base.respSessions.map (fun x =>
            if x.sid == sid then { x with tested := true } else x) } }
      let dkOut := if secb then
          (match r.tag? with | some t => lookupKey pst.prfCache t | none => r.detKeyReal)
        else
          (match pst.base.respSessions.find? (fun x => x.sid == sid) with
           | some x => x.drKeyRand | none => default)
      if isDeadReal P tbl pst'.base then pure none else k (.drKeyResp dkOut) pst') =ᵈ
    ((match r.tag? with
      | some t => evalPrfCache dst.tested t
      | none => pure (r.detKeyReal, dst.tested)) >>= fun (dkOut, tested') =>
        let dst' : DefState S := { dst with respSessions := resp', tested := tested' }
        if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k (.drKeyResp dkOut)) := by
  dsimp only
  set resp' := dst.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x)
  let dstBase : DefState S := { dst with respSessions := resp' }
  have hrMem := List.mem_of_find?_eq_some hFindR
  have hrSid : r.sid = sid := by simpa using List.find?_some hFindR
  have hMapEq : ∀ prfMap randMap,
      (dst.respSessions.map (assembleResp prfMap randMap)).map
        (fun x => if x.sid == sid then { x with tested := true } else x) =
      resp'.map (assembleResp prfMap randMap) := by
    intro prfMap randMap
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    by_cases h : (x.sid == sid) = true <;> simp [h, assembleResp]
  have hDeadIndep : ∀ tested',
      isDeadDef P tbl { dst with respSessions := resp', tested := tested' } = isDeadDef P tbl dstBase := fun _ => rfl
  by_cases hDeadPost : isDeadDef P tbl dstBase = true
  · have hLhs :
        (fill secb dst >>= fun pst =>
          let pst' : HndlPrfState S := { pst with
            base := { pst.base with
              respSessions := pst.base.respSessions.map (fun x =>
                if x.sid == sid then { x with tested := true } else x) } }
          let dkOut := if secb then
              (match r.tag? with | some t => lookupKey pst.prfCache t | none => r.detKeyReal)
            else
              (match pst.base.respSessions.find? (fun x => x.sid == sid) with
               | some x => x.drKeyRand | none => default)
          if isDeadReal P tbl pst'.base then pure none else k (.drKeyResp dkOut) pst') =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      unfold fill; simp only [bind_assoc, pure_bind]
      refine (evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_).trans
        ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_const _ (pure none)).trans (evalDistEq_bind_const _ (pure none)))
      have hBaseEq :
          ({ (assembleState secb dst prfMap randMap).base with
             respSessions := (assembleState secb dst prfMap randMap).base.respSessions.map
               (fun x => if x.sid == sid then { x with tested := true } else x) } : KeyIndState S) =
          (assembleState secb dstBase prfMap randMap).base := by
        unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
      rw [hBaseEq, isDeadReal_assemble, hDeadPost]; simp only [↓reduceIte]; rfl
    have hRhs :
        ((match r.tag? with
          | some t => evalPrfCache dst.tested t
          | none => pure (r.detKeyReal, dst.tested)) >>= fun (dkOut, tested') =>
            if isDeadDef P tbl { dst with respSessions := resp', tested := tested' } then pure none
            else fill secb { dst with respSessions := resp', tested := tested' } >>= k (.drKeyResp dkOut)) =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      refine (evalDistEq_bind_right_of_mem_support _ fun resT _ => ?_).trans
        (evalDistEq_bind_const _ (pure none))
      rcases resT with ⟨dkOut, tested'⟩
      dsimp only
      rw [hDeadIndep, hDeadPost]; simp only [↓reduceIte]; rfl
    exact hLhs.trans hRhs.symm
  · have hAlivePost : isDeadDef P tbl dstBase = false := Bool.eq_false_iff.mpr hDeadPost
    -- From `hAlivePost = false`, `(respTagSlot? P tbl r.sid r.hdr.kemCt).isNone = false`, so `r.tag? = some t`!
    obtain ⟨kB, j, _, _, _, hRB, _, _, _, _, _, _, _, _, _, _, _, _, hRTagWf⟩ := hInv.resp_wf r hrMem
    have hSlotSome : (findHonestCtSlot S P tbl (spkFlatIdx S kB j) r.hdr.kemCt).isNone = false := by
      cases hS : findHonestCtSlot S P tbl (spkFlatIdx S kB j) r.hdr.kemCt
      · exfalso
        unfold isDeadDef dstBase resp' at hAlivePost
        simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
          Bool.or_eq_true, Bool.not_eq_true'] at hAlivePost
        have hMem' : { r with tested := true } ∈
            dst.respSessions.map (fun x => if x.sid == sid then { x with tested := true } else x) :=
          List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
        exact hAlivePost.2 { r with tested := true } hMem'
          ⟨rfl, Or.inl (Or.inl (Or.inr (by simp [Hop4Base.respTagSlot?, hRB, hS])))⟩
      · rfl
    cases hRT : r.tag? with
    | none =>
      rw [hRTagWf] at hRT
      cases hS : findHonestCtSlot S P tbl (spkFlatIdx S kB j) r.hdr.kemCt <;>
        simp [hS] at hRT hSlotSome
    | some t =>
      have htMem : t ∈ dst.prfTags := hInv.resp_tag_mem r hrMem t hRT
      obtain ⟨resT0, hResT0⟩ := support_evalPrfCache_nonempty dst.tested t
      have hInv0 := hInvPost resT0.2 (by simpa [hRT] using ⟨resT0.1, hResT0⟩)
      have hTstSome0 : (resT0.2.find? (fun p => p.1 == t)).isSome = true := by
        unfold evalPrfCache at hResT0
        cases hF : dst.tested.find? (fun p => p.1 == t) with
        | some p => simp only [hF, mem_support_pure_iff] at hResT0; rw [hResT0]; simp [hF]
        | none =>
          simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at hResT0
          rcases hResT0 with ⟨dk, _, hEq⟩; rw [hEq]; simp
      have hExpNone : dst.exposed.find? (fun p => p.1 == t) = none :=
        exposed_find?_none_of_alive_test hWf hVal hNoPk hInv0 hAlivePost hTstSome0
      have hLhsClean :
          (fill secb dst >>= fun pst =>
            let pst' : HndlPrfState S := { pst with
              base := { pst.base with
                respSessions := pst.base.respSessions.map (fun x =>
                  if x.sid == sid then { x with tested := true } else x) } }
            let dkOut := if secb then lookupKey pst.prfCache t
              else (match pst.base.respSessions.find? (fun x => x.sid == sid) with
                    | some x => x.drKeyRand | none => default)
            if isDeadReal P tbl pst'.base then pure none else k (.drKeyResp dkOut) pst') =ᵈ
          (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
            fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
              k (.drKeyResp (if secb then lookupKey prfMap t else lookupKey randMap r.randId))
                (assembleState secb dstBase prfMap randMap)) := by
        unfold fill; simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
        have hStEq :
            ({ (assembleState secb dst prfMap randMap) with
               base := { (assembleState secb dst prfMap randMap).base with
                 respSessions := (assembleState secb dst prfMap randMap).base.respSessions.map
                   (fun x => if x.sid == sid then { x with tested := true } else x) } } : HndlPrfState S) =
            assembleState secb dstBase prfMap randMap := by
          unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
        have hBaseEq :
            ({ (assembleState secb dst prfMap randMap).base with
               respSessions := (assembleState secb dst prfMap randMap).base.respSessions.map
                 (fun x => if x.sid == sid then { x with tested := true } else x) } : KeyIndState S) =
            (assembleState secb dstBase prfMap randMap).base := by
          unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
        rw [hStEq, hBaseEq, isDeadReal_assemble, hAlivePost]
        simp only [Bool.false_eq_true, ↓reduceIte, assembleState]
        rw [find?_map_assembleResp, hFindR]
        simp only [Option.map_some, assembleResp]
        rfl
      refine hLhsClean.trans ?_
      cases hFindT : dst.tested.find? (fun p => p.1 == t) with
      | some pt =>
        have hptKey : pt.1 = t := by simpa using List.find?_some hFindT
        have hFindT' : dst.tested.find? (fun p => p.1 == t) = some (t, pt.2) := by
          rw [hFindT, ← hptKey]
        unfold evalPrfCache
        simp only [hFindT, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill,
          bind_assoc]
        cases secb with
        | true =>
          have hKnown : (prfKnown true dst).find? (fun p => p.1 == t) = some (t, pt.2) := by
            simp only [prfKnown, ↓reduceIte, List.find?_append, hExpNone, Option.none_or, hFindT']
          have hPK : prfKnown true dstBase = prfKnown true dst := rfl
          have hRK : randKnown true dstBase = randKnown true dst := rfl
          rw [hPK, hRK]
          refine evalDistEq_bind_right_of_mem_support _ fun prfMap hPrf =>
            evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
          rw [lookupKey_of_find?_some (fillList_find?_of_known hPrf htMem hKnown)]
          rfl
        | false =>
          have hRKFind : (randKnownFalse dst).find? (fun p => p.1 == r.randId) = some (r.randId, pt.2) := by
            have hptMem := List.mem_of_find?_eq_some hFindT
            rcases hInv.tested_src pt hptMem with ⟨s0, hs0, hs0Tag, hs0T⟩ | ⟨r0, hr0, hr0Tag, hr0T⟩
            · rw [hptKey] at hs0Tag
              have hs0Pq : s0.pqspkHonest = true := by
                cases hPq : s0.pqspkHonest
                · exfalso
                  unfold isDeadDef at hAlive
                  simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
                    Bool.or_eq_true, Bool.not_eq_true'] at hAlive
                  exact hAlive.1 s0 hs0 ⟨hs0T, Or.inl (Or.inl (Or.inr hPq))⟩
                · rfl
              have hPart := defInv_backward_partner_tag hWf hVal hNoPk hInv hs0 hrMem hs0Pq hs0Tag hRT
              have hRidEq := (hInv.init_resp_rid_iff s0 hs0 r hrMem).mpr hPart
              rw [← hRidEq]
              exact randKnownFalse_find_of_tested_init hInv hs0 hs0T hs0Tag hFindT'
            · rw [hptKey] at hr0Tag
              have hr0Eq := defInv_resp_tag_inj hWf hInv hr0 hrMem hr0Tag hRT
              subst hr0Eq
              exact randKnownFalse_find_of_tested_resp hWf hNoPk hNoCt hInv hAlive hrMem hr0T hRT hFindT'
          have hInvSame : DefInv S P tbl dstBase := by
            refine hInvPost dst.tested ?_
            simp only [hRT]
            exact ⟨pt.2, by unfold evalPrfCache; simp [hFindT]⟩
          have hRKCongr : fillList (randKnownFalse dstBase) (ridList dst.nextRid) =
              fillList (randKnownFalse dst) (ridList dst.nextRid) := by
            refine fillList_congr_known _ _ (ridList dst.nextRid) fun rid _ => ?_
            by_cases hEqRid : rid = r.randId
            · subst hEqRid
              rw [hRKFind]
              have hrMem' : { r with tested := true } ∈ dstBase.respSessions :=
                List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
              exact randKnownFalse_find_of_tested_resp hWf hNoPk hNoCt hInvSame hAlivePost hrMem' rfl hRT hFindT'
            · have hRespEq :
                  (dstBase.respSessions.filterMap fun x =>
                    if x.tested then
                      match x.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) =
                  (dst.respSessions.filterMap fun x =>
                    if x.tested then
                      match x.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) := by
                have hSub : ∀ L : List (DefRespEntry S),
                    (∀ x ∈ L, x.sid = sid → x.randId = r.randId) →
                    ((L.map (fun x => if x.sid == sid then { x with tested := true } else x)).filterMap fun x =>
                      if x.tested then
                        match x.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) =
                    (L.filterMap fun x =>
                      if x.tested then
                        match x.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    have hih := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
                    simp only [List.map_cons, List.filterMap_cons]
                    by_cases hxSid : x.sid = sid
                    · have hxRid : x.randId = r.randId := hL x List.mem_cons_self hxSid
                      have hBeqSid : (x.sid == sid) = true := beq_iff_eq.mpr hxSid
                      have hBeqRid : (x.randId == rid) = false :=
                        beq_false_of_ne (hxRid.symm ▸ Ne.symm hEqRid)
                      simp only [hBeqSid, ↓reduceIte]
                      cases hxT : x.tested <;> cases hxTag : x.tag? <;>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                      all_goals try exact hih
                      all_goals
                        cases dst.tested.find? (fun p => p.1 == _) <;>
                          simp only [Option.map_none, Option.map_some, List.find?_cons, hBeqRid, hih]
                    · have hBeqSid : (x.sid == sid) = false := beq_false_of_ne hxSid
                      simp only [hBeqSid, Bool.false_eq_true, ↓reduceIte]
                      cases (if x.tested then match x.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                        | none => none
                        else none) with
                      | none => exact hih
                      | some y =>
                        simp only [List.find?_cons]
                        cases (y.1 == rid)
                        · exact hih
                        · rfl
                exact hSub dst.respSessions fun x hx hS => by
                  rw [eq_of_mem_nodup_map hInv.resp_sid_nodup hx hrMem (hS.trans hrSid.symm)]
              unfold randKnownFalse
              dsimp only [dstBase] at hRespEq ⊢
              rw [List.find?_append, List.find?_append]
              exact congrArg (Option.or _) hRespEq
          have hPK : prfKnown false dstBase = prfKnown false dst := rfl
          simp only [Bool.false_eq_true, ↓reduceIte, randKnown]
          rw [hRKCongr]
          refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
            evalDistEq_bind_right_of_mem_support _ fun randMap hRand => ?_
          have hFindR' := fillList_find?_of_known hRand
            ((mem_ridList_iff dst.nextRid r.randId).mpr (hInv.resp_rid_lt r hrMem)) hRKFind
          rw [lookupKey_of_find?_some hFindR']
      | none =>
        unfold evalPrfCache
        simp only [hFindT, bind_assoc, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true,
          ↓reduceIte, fill]
        cases secb with
        | true =>
          have hKnownNone : (prfKnown true dst).find? (fun p => p.1 == t) = none := by
            simp only [prfKnown, ↓reduceIte, List.find?_append, hExpNone, hFindT, Option.none_or]
          have hUpd := fillList_update_known (prfKnown true dst) dst.prfTags hInv.prfTags_nodup
            t htMem hKnownNone
          have hBind := hUpd.bind_left (fun res : DRKey × List (Tag × DRKey) =>
            fillList [] (ridList dst.nextRid) >>= fun randMap =>
              k (.drKeyResp res.1) (assembleState true dstBase res.2 randMap))
          simp only [bind_assoc, pure_bind] at hBind
          refine hBind.trans ?_
          refine evalDistEq_bind_right_of_mem_support _ fun dk _ => ?_
          have hPKCongr : fillList (prfKnown true { dstBase with tested := (t, dk) :: dst.tested }) dst.prfTags =
              fillList ((t, dk) :: prfKnown true dst) dst.prfTags := by
            refine fillList_congr_known _ _ dst.prfTags fun x _ => ?_
            simp only [prfKnown, dstBase, ↓reduceIte, List.find?_append, List.find?_cons]
            by_cases hxt : t = x
            · subst hxt; simp [hExpNone]
            · simp [beq_false_of_ne hxt]
          have hRK : randKnown true { dstBase with tested := (t, dk) :: dst.tested } = [] := rfl
          dsimp only [dstBase] at hPKCongr hRK ⊢
          rw [hPKCongr, hRK]; rfl
        | false =>
          have hNoTestedRid : (randKnownFalse dst).find? (fun p => p.1 == r.randId) = none := by
            refine randKnownFalse_find_eq_none_of_no_tested ?_ ?_
            · intro s hs hRidEq
              have hPart := (hInv.init_resp_rid_iff s hs r hrMem).mp hRidEq
              cases hT : s.tested
              · rfl
              · exfalso
                have hsPq : s.pqspkHonest = true := by
                  cases hPq : s.pqspkHonest
                  · exfalso
                    unfold isDeadDef at hAlive
                    simp only [Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true,
                      Bool.or_eq_true, Bool.not_eq_true'] at hAlive
                    exact hAlive.1 s hs ⟨hT, Or.inl (Or.inl (Or.inr hPq))⟩
                  · rfl
                have hSTag : s.tag? = some t :=
                  (defInv_forward_partner_tag hWf hNoPk hNoCt hInv hs hrMem hsPq hPart).trans hRT
                have hSome := hInv.init_tested_in s hs hT t hSTag
                rw [hFindT] at hSome; simp at hSome
            · intro r0 hr0 hRidEq
              have hr0Eq := hInv.resp_rid_inj r0 hr0 r hrMem hRidEq
              rw [hr0Eq]
              cases hT : r.tested
              · rfl
              · exfalso
                have hSome := hInv.resp_tested_in r hrMem hT t hRT
                rw [hFindT] at hSome; simp at hSome
          simp only [Bool.false_eq_true, ↓reduceIte, randKnown]
          have hUpd := fillList_update_known (randKnownFalse dst) (ridList dst.nextRid)
            (ridList_nodup dst.nextRid) r.randId
            ((mem_ridList_iff dst.nextRid r.randId).mpr (hInv.resp_rid_lt r hrMem)) hNoTestedRid
          have hBind : ∀ prfMap,
              (fillList (randKnownFalse dst) (ridList dst.nextRid) >>= fun randMap =>
                k (.drKeyResp (lookupKey randMap r.randId)) (assembleState false dstBase prfMap randMap)) =ᵈ
              (sampleDRKey96 >>= fun dk =>
                fillList ((r.randId, dk) :: randKnownFalse dst) (ridList dst.nextRid) >>= fun randMap =>
                  k (.drKeyResp dk) (assembleState false dstBase prfMap randMap)) := by
            intro prfMap
            have hB := hUpd.bind_left (fun res : DRKey × List (Nat × DRKey) =>
              k (.drKeyResp res.1) (assembleState false dstBase prfMap res.2))
            simpa only [bind_assoc, pure_bind, lookupKey] using hB
          refine (evalDistEq_bind_right_of_mem_support _ fun prfMap _ => hBind prfMap).trans
            ((evalDistEq_bind_bind_swap (fillList (prfKnown false dst) dst.prfTags) sampleDRKey96 _).trans
              (evalDistEq_bind_right_of_mem_support _ fun dk hdk => ?_))
          have hInvNew : DefInv S P tbl { dstBase with tested := (t, dk) :: dst.tested } := by
            refine hInvPost ((t, dk) :: dst.tested) ?_
            simp only [hRT]
            refine ⟨dk, ?_⟩
            unfold evalPrfCache
            simp only [hFindT, mem_support_bind_iff, mem_support_pure_iff]
            exact ⟨dk, hdk, rfl⟩
          have hRKCongr :
              fillList (randKnownFalse { dstBase with tested := (t, dk) :: dst.tested }) (ridList dst.nextRid) =
              fillList ((r.randId, dk) :: randKnownFalse dst) (ridList dst.nextRid) := by
            refine fillList_congr_known _ _ (ridList dst.nextRid) fun rid _ => ?_
            by_cases hEqRid : rid = r.randId
            · subst hEqRid
              have hrMem' : { r with tested := true } ∈ dstBase.respSessions :=
                List.mem_map.mpr ⟨r, hrMem, by simp [hrSid]⟩
              have hFindNew : ((t, dk) :: dst.tested).find? (fun p => p.1 == t) = some (t, dk) := by simp
              rw [randKnownFalse_find_of_tested_resp hWf hNoPk hNoCt hInvNew hAlivePost hrMem' rfl hRT hFindNew]
              simp
            · have hBeqRid : (r.randId == rid) = false := beq_false_of_ne (Ne.symm hEqRid)
              rw [List.find?_cons, hBeqRid]
              have hOtherTst : ∀ s ∈ dst.sessions, s.tested = true → ∀ t', s.tag? = some t' → t ≠ t' := by
                intro s hs hT t' ht' heq; subst heq
                have hSome := hInv.init_tested_in s hs hT t ht'
                rw [hFindT] at hSome; simp at hSome
              have hOtherRespTst : ∀ x ∈ dst.respSessions, x.tested = true → ∀ t', x.tag? = some t' → t ≠ t' := by
                intro x hx hT t' ht' heq; subst heq
                have hSome := hInv.resp_tested_in x hx hT t ht'
                rw [hFindT] at hSome; simp at hSome
              have hInitEq :
                  (dst.sessions.filterMap fun s =>
                    if s.tested then
                      match s.tag? with
                      | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                      | none => none
                    else none) =
                  (dst.sessions.filterMap fun s =>
                    if s.tested then
                      match s.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                      | none => none
                    else none) := by
                have hSub : ∀ L : List (DefInitEntry S), (∀ s ∈ L, s ∈ dst.sessions) →
                    (L.filterMap fun s =>
                      if s.tested then
                        match s.tag? with
                        | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                        | none => none
                      else none) =
                    (L.filterMap fun s =>
                      if s.tested then
                        match s.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (s.randId, p.2))
                        | none => none
                      else none) := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    have hih := ih (fun s hs => hL s (List.mem_cons_of_mem x hs))
                    have hxMem := hL x List.mem_cons_self
                    simp only [List.filterMap_cons]
                    cases hxT : x.tested
                    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
                    · simp only [↓reduceIte]
                      cases hxTag : x.tag? with
                      | none => exact hih
                      | some t' =>
                        have hne := hOtherTst x hxMem hxT t' hxTag
                        simp only [List.find?_cons, beq_false_of_ne hne]
                        cases dst.tested.find? (fun p => p.1 == t') with
                        | none => simp only [Option.map_none]; exact hih
                        | some p => simp only [Option.map_some]; exact congrArg _ hih
                exact hSub dst.sessions (fun _ h => h)
              have hRespEq :
                  (dstBase.respSessions.filterMap fun x =>
                    if x.tested then
                      match x.tag? with
                      | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) =
                  (dst.respSessions.filterMap fun x =>
                    if x.tested then
                      match x.tag? with
                      | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                      | none => none
                    else none).find? (fun p => p.1 == rid) := by
                have hSub : ∀ L : List (DefRespEntry S),
                    (∀ x ∈ L, x ∈ dst.respSessions) →
                    ((L.map (fun x => if x.sid == sid then { x with tested := true } else x)).filterMap fun x =>
                      if x.tested then
                        match x.tag? with
                        | some t' => (((t, dk) :: dst.tested).find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) =
                    (L.filterMap fun x =>
                      if x.tested then
                        match x.tag? with
                        | some t' => (dst.tested.find? (fun p => p.1 == t')).map (fun p => (x.randId, p.2))
                        | none => none
                      else none).find? (fun p => p.1 == rid) := by
                  intro L hL
                  induction L with
                  | nil => rfl
                  | cons x xs ih =>
                    have hih := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
                    have hxMem := hL x List.mem_cons_self
                    simp only [List.map_cons, List.filterMap_cons]
                    by_cases hxSid : x.sid = sid
                    · have hxEq : x = r := eq_of_mem_nodup_map hInv.resp_sid_nodup hxMem hrMem (hxSid.trans hrSid.symm)
                      rw [hxEq]
                      simp only [hrSid, beq_self_eq_true, ↓reduceIte, hRT, List.find?_cons,
                        Option.map_some, hBeqRid]
                      cases hT : r.tested
                      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
                      · simp only [↓reduceIte, hFindT, Option.map_none]; exact hih
                    · have hBeqSid : (x.sid == sid) = false := beq_false_of_ne hxSid
                      simp only [hBeqSid, Bool.false_eq_true, ↓reduceIte]
                      cases hxT : x.tested
                      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
                      · simp only [↓reduceIte]
                        cases hxTag : x.tag? with
                        | none => exact hih
                        | some t' =>
                          have hne := hOtherRespTst x hxMem hxT t' hxTag
                          simp only [List.find?_cons, beq_false_of_ne hne]
                          cases dst.tested.find? (fun p => p.1 == t') with
                          | none => exact hih
                          | some p =>
                            simp only [Option.map_some, List.find?_cons]
                            cases (x.randId == rid)
                            · exact hih
                            · rfl
                exact hSub dst.respSessions (fun _ h => h)
              unfold randKnownFalse
              dsimp only [dstBase] at hRespEq ⊢
              rw [List.find?_append, List.find?_append]
              exact congrArg₂ Option.or (congrArg (List.find? _) hInitEq) hRespEq
          dsimp only [dstBase] at hRKCongr ⊢
          rw [← hRKCongr]; rfl

private theorem fill_commute_reveal_state {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false)
    (secb : Bool) (dst dstBase : DefState S) (hInv : DefInv S P tbl dst)
    (detKeyReal : DRKey) (tag? : Option Tag)
    (hTagMem : ∀ t, tag? = some t → t ∈ dst.prfTags)
    (hBaseFields : dstBase.prfTags = dst.prfTags ∧ dstBase.nextRid = dst.nextRid ∧
      dstBase.exposed = dst.exposed ∧ dstBase.tested = dst.tested ∧
      (∀ exposed', randKnown secb { dstBase with exposed := exposed' } = randKnown secb dst))
    (hInvPost : ∀ exposed',
      (match tag? with
       | some t => ∃ dkOut, (dkOut, exposed') ∈ support (evalPrfCache dst.exposed t)
       | none => exposed' = dst.exposed) →
      DefInv S P tbl { dstBase with exposed := exposed' })
    (k : KeyIndResponse → HndlPrfState S → ProbComp (Option Bool)) :
    (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
      fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
        let dkOut := match (generalizing := false) tag? with | some t => lookupKey prfMap t | none => detKeyReal
        if isDeadReal P tbl (assembleState secb dstBase prfMap randMap).base then pure none
        else k (.drKeyResp dkOut) (assembleState secb dstBase prfMap randMap)) =ᵈ
    ((match (generalizing := false) tag? with
      | some t => evalPrfCache dst.exposed t
      | none => pure (detKeyReal, dst.exposed)) >>= fun (dkOut, exposed') =>
        let dst' : DefState S := { dstBase with exposed := exposed' }
        if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k (.drKeyResp dkOut)) := by
  have hDeadIndep : ∀ exposed',
      isDeadDef P tbl { dstBase with exposed := exposed' } = isDeadDef P tbl dstBase := fun _ => rfl
  by_cases hDeadPost : isDeadDef P tbl dstBase = true
  · have hLhs :
        (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
          fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
            let dkOut := match (generalizing := false) tag? with | some t => lookupKey prfMap t | none => detKeyReal
            if isDeadReal P tbl (assembleState secb dstBase prfMap randMap).base then pure none
            else k (.drKeyResp dkOut) (assembleState secb dstBase prfMap randMap)) =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      refine (evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_).trans
        ((evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_const _ (pure none)).trans (evalDistEq_bind_const _ (pure none)))
      rw [isDeadReal_assemble, hDeadPost]; simp only [↓reduceIte]; rfl
    have hRhs :
        ((match (generalizing := false) tag? with
          | some t => evalPrfCache dst.exposed t
          | none => pure (detKeyReal, dst.exposed)) >>= fun (dkOut, exposed') =>
            if isDeadDef P tbl { dstBase with exposed := exposed' } then pure none
            else fill secb { dstBase with exposed := exposed' } >>= k (.drKeyResp dkOut)) =ᵈ
        (pure none : ProbComp (Option Bool)) := by
      refine (evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_).trans
        (evalDistEq_bind_const _ (pure none))
      rcases resE with ⟨dkOut, exposed'⟩
      dsimp only
      rw [hDeadIndep, hDeadPost]; simp only [↓reduceIte]; rfl
    exact hLhs.trans hRhs.symm
  · have hAlivePost : isDeadDef P tbl dstBase = false := Bool.eq_false_iff.mpr hDeadPost
    have hLhsClean :
        (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
          fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
            let dkOut := match (generalizing := false) tag? with | some t => lookupKey prfMap t | none => detKeyReal
            if isDeadReal P tbl (assembleState secb dstBase prfMap randMap).base then pure none
            else k (.drKeyResp dkOut) (assembleState secb dstBase prfMap randMap)) =ᵈ
        (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
          fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
            k (.drKeyResp (match (generalizing := false) tag? with | some t => lookupKey prfMap t | none => detKeyReal))
              (assembleState secb dstBase prfMap randMap)) := by
      refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
      rw [isDeadReal_assemble, hAlivePost]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    refine hLhsClean.trans ?_
    cases tag? with
    | none =>
      simp only [pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill, bind_assoc]
      have hPK : prfKnown secb { dstBase with exposed := dst.exposed } = prfKnown secb dst := by
        unfold prfKnown; cases secb <;> simp [hBaseFields.2.2.2.1]
      rw [hPK, hBaseFields.2.2.2.2 dst.exposed, hBaseFields.1, hBaseFields.2.1]
      rfl
    | some t =>
      simp only [bind_assoc, pure_bind, hDeadIndep, hAlivePost, Bool.false_eq_true, ↓reduceIte, fill]
      obtain ⟨resE0, hResE0⟩ := support_evalPrfCache_nonempty dst.exposed t
      have hInv0 := hInvPost resE0.2 ⟨resE0.1, hResE0⟩
      have hExpSome0 : (resE0.2.find? (fun p => p.1 == t)).isSome = true := by
        unfold evalPrfCache at hResE0
        cases hF : dst.exposed.find? (fun p => p.1 == t) with
        | some p => simp only [hF, mem_support_pure_iff] at hResE0; rw [hResE0]; simp [hF]
        | none =>
          simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at hResE0
          rcases hResE0 with ⟨dk, _, hEq⟩; rw [hEq]; simp
      have hNotTst : dst.tested.find? (fun p => p.1 == t) = none := by
        have h := tested_find?_none_of_alive_expose hWf hVal hNoPk hInv0 hAlivePost hExpSome0
        simpa only [hBaseFields.2.2.2.1] using h
      refine (fillList_expose_existing_tag secb dst hInv.prfTags_nodup (hTagMem t rfl) hNotTst
        (fun dk prfMap =>
          fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
            k (.drKeyResp dk) (assembleState secb dstBase prfMap randMap))).trans ?_
      refine evalDistEq_bind_right_of_mem_support _ fun resE _ => ?_
      have hPK : prfKnown secb { dstBase with exposed := resE.2 } =
          prfKnown secb { dst with exposed := resE.2 } := by
        unfold prfKnown; cases secb <;> simp [hBaseFields.2.2.2.1]
      rw [hPK, hBaseFields.2.2.2.2 resE.2, hBaseFields.1, hBaseFields.2.1]
      rfl

/-- Master single-step commutation between `hndlPrfHybridImpl` (at `k = M`) and `hndlDeferredImpl`
through `fill secb dst` modulo early-abort (`isDeadReal` / `isDeadDef`). -/
private theorem fill_step_commute {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false) (hNoEk : hasEkCollision P tbl = false)
    (hNoCt : hasCtCollision P tbl = false)
    (secb : Bool) (q : KeyIndQuery S) (dst : DefState S)
    (hInv : DefInv S P tbl dst) (hAlive : isDeadDef P tbl dst = false)
    (k : (keyIndSpec S).Range q → HndlPrfState S → ProbComp (Option Bool)) :
    (fill secb dst >>= fun pst =>
      (hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl q).run pst >>= fun (out, pst') =>
        if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
    ((hndlDeferredImpl S P tbl q).run dst >>= fun (out, dst') =>
      if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) := by
  have hNoneRet : (fill secb dst >>= fun pst =>
      if isDeadReal P tbl pst.base then pure none else k .noneResp pst) =ᵈ
      (if isDeadDef P tbl dst then pure none else fill secb dst >>= k .noneResp) := by
    rw [hAlive]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold fill; simp only [bind_assoc, pure_bind]
    refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
      evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
    rw [isDeadReal_assemble, hAlive]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  cases q with
  | initPrin u =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl1KeyReal,
      hndlDeferredImpl]
    cases hA : dst.principals.any (fun (idx, _) => idx == u.val)
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hA, Bool.false_eq_true, ↓reduceIte]
      have hLhsSwap :
          (fill secb dst >>= fun pst =>
            if pst.base.principals.any (fun (idx, _) => idx == u.val) then
              if isDeadReal P tbl pst.base then pure none else k .noneResp pst
            else
              sampleScalar32 >>= fun secIKA0 =>
                let entry : PrincipalEntry := {
                  secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0, secIKAsign := secIKA0,
                  ikSignPk := P.x25519Base secIKA0, corrupted := false }
                let pst' : HndlPrfState S := { pst with
                  base := { pst.base with principals := (u.val, entry) :: pst.base.principals } }
                if isDeadReal P tbl pst'.base then pure none
                else k (.initPrinResp entry.ikAPk entry.ikSignPk) pst') =ᵈ
          (sampleScalar32 >>= fun secIKA0 =>
            let entry : PrincipalEntry := {
              secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0, secIKAsign := secIKA0,
              ikSignPk := P.x25519Base secIKA0, corrupted := false }
            let dst' : DefState S := { dst with principals := (u.val, entry) :: dst.principals }
            fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
              fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
                if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
                else k (.initPrinResp entry.ikAPk entry.ikSignPk)
                  (assembleState secb dst' prfMap randMap)) := by
        have hSwap :
            (fill secb dst >>= fun pst =>
              sampleScalar32 >>= fun secIKA0 =>
                let entry : PrincipalEntry := {
                  secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0, secIKAsign := secIKA0,
                  ikSignPk := P.x25519Base secIKA0, corrupted := false }
                let pst' : HndlPrfState S := { pst with
                  base := { pst.base with principals := (u.val, entry) :: pst.base.principals } }
                if isDeadReal P tbl pst'.base then pure none
                else k (.initPrinResp entry.ikAPk entry.ikSignPk) pst') =ᵈ
            (sampleScalar32 >>= fun secIKA0 =>
              fill secb dst >>= fun pst =>
                let entry : PrincipalEntry := {
                  secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0, secIKAsign := secIKA0,
                  ikSignPk := P.x25519Base secIKA0, corrupted := false }
                let pst' : HndlPrfState S := { pst with
                  base := { pst.base with principals := (u.val, entry) :: pst.base.principals } }
                if isDeadReal P tbl pst'.base then pure none
                else k (.initPrinResp entry.ikAPk entry.ikSignPk) pst') :=
          evalDistEq_bind_bind_swap (fill secb dst) sampleScalar32 _
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hSwap.trans ?_)
        · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          simp only [assembleState, hA, Bool.false_eq_true, ↓reduceIte]; rfl
        · refine evalDistEq_bind_right_of_mem_support _ fun secIKA0 _ => ?_
          unfold fill; simp only [bind_assoc, pure_bind]; rfl
      refine (evalDistEq_bind_right_of_mem_support _ fun pst _ => ?_).trans (hLhsSwap.trans ?_)
      · cases pst.base.principals.any (fun (idx, _) => idx == u.val) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind] <;> rfl
      · refine evalDistEq_bind_right_of_mem_support _ fun secIKA0 _ => ?_
        let entry : PrincipalEntry := {
          secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0, secIKAsign := secIKA0,
          ikSignPk := P.x25519Base secIKA0, corrupted := false }
        let dst' : DefState S := { dst with principals := (u.val, entry) :: dst.principals }
        exact fill_commute_meta_det P tbl secb dst dst' (.initPrinResp entry.ikAPk entry.ikSignPk)
          hAlive ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hA, ↓reduceIte]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      simp only [assembleState, StateT.run_pure, 
        hA, ↓reduceIte]; rfl
  | corruptIK u =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    cases hF : dst.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hF]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      simp only [assembleState, hF, StateT.run_pure]; rfl
    | some pU =>
      let dst' : DefState S := { dst with
        principals := dst.principals.map (fun (idx, e) =>
          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) }
      simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, hF]
      have hLhs :
          (fill secb dst >>= fun pst =>
            (liftKeyIndToPrf (pqxdhKeyIndImpl false S P (.corruptIK u))).run pst >>=
              fun (out, pst') => if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
          (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
            fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
              if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
              else k (.corrResp pU.2.secIKA0 pU.2.secIKAsign) (assembleState secb dst' prfMap randMap)) := by
        unfold fill; simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
        simp only [liftKeyIndToPrf, pqxdhKeyIndImpl, assembleState, dst', hF, StateT.run_bind,
          StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind]
        rfl
      exact hLhs.trans (fill_commute_meta_det P tbl secb dst dst' (.corrResp pU.2.secIKA0 pU.2.secIKAsign)
        hAlive ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k)
  | genSPK u j =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, hndlDeferredImpl]
    cases hA : dst.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · cases hP : dst.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hA,
          Bool.false_eq_true, ↓reduceIte, hP]
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
        unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
        simp only [assembleState, hA, Bool.false_eq_true, ↓reduceIte, hP, StateT.run_pure]
        rfl
      | some uP =>
        let coinsComp : ProbComp (Bytes × Bytes × Bytes) :=
          sampleScalar32 >>= fun spkSk =>
            sampleRandom64 >>= fun rSpk =>
              sampleRandom64 >>= fun rPq => pure (spkSk, rSpk, rPq)
        have hLhsEq :
            (fill secb dst >>= fun pst =>
              (hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl (.genSPK u j)).run pst >>=
                fun (out, pst') => if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
            (coinsComp >>= fun (spkSk, rSpk, rPq) =>
              let spkPk := P.x25519Base spkSk
              let spkSig := P.sigSign uP.2.secIKAsign (encodeEC spkPk) rSpk
              let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
              let pqspkSig := P.sigSign uP.2.secIKAsign (encodeKEM pqspkPk) rPq
              let bEntry : SpkBundleEntry := {
                spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
                pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
              let dst' : DefState S := { dst with spkBundles := ((u.val, j.val), bEntry) :: dst.spkBundles }
              let out : KeyIndResponse := .bundleResp {
                ikB := uP.2.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
                opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
              fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
                fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
                  if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
                  else k out (assembleState secb dst' prfMap randMap)) := by
          have hSwap :
              (fill secb dst >>= fun pst =>
                coinsComp >>= fun (spkSk, rSpk, rPq) =>
                  let spkPk := P.x25519Base spkSk
                  let spkSig := P.sigSign uP.2.secIKAsign (encodeEC spkPk) rSpk
                  let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
                  let pqspkSig := P.sigSign uP.2.secIKAsign (encodeKEM pqspkPk) rPq
                  let bEntry : SpkBundleEntry := {
                    spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
                    pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
                  let pst' : HndlPrfState S := { pst with
                    base := { pst.base with spkBundles := ((u.val, j.val), bEntry) :: pst.base.spkBundles } }
                  let out : KeyIndResponse := .bundleResp {
                    ikB := uP.2.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
                    opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
                  if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
              (coinsComp >>= fun (spkSk, rSpk, rPq) =>
                fill secb dst >>= fun pst =>
                  let spkPk := P.x25519Base spkSk
                  let spkSig := P.sigSign uP.2.secIKAsign (encodeEC spkPk) rSpk
                  let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
                  let pqspkSig := P.sigSign uP.2.secIKAsign (encodeKEM pqspkPk) rPq
                  let bEntry : SpkBundleEntry := {
                    spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
                    pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
                  let pst' : HndlPrfState S := { pst with
                    base := { pst.base with spkBundles := ((u.val, j.val), bEntry) :: pst.base.spkBundles } }
                  let out : KeyIndResponse := .bundleResp {
                    ikB := uP.2.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
                    opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
                  if isDeadReal P tbl pst'.base then pure none else k out pst') :=
            evalDistEq_bind_bind_swap (fill secb dst) coinsComp _
          refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hSwap.trans ?_)
          · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
            rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
            simp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, assembleState,
              StateT.run_bind, StateT.run_get, StateT.run_monadLift,
              monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
              hA, Bool.false_eq_true, ↓reduceIte, hP, coinsComp]
            rfl
          · refine evalDistEq_bind_right_of_mem_support _ fun c _ => ?_
            unfold fill; simp only [bind_assoc, pure_bind]; rfl
        have hMid :
            (coinsComp >>= fun (spkSk, rSpk, rPq) =>
              let spkPk := P.x25519Base spkSk
              let spkSig := P.sigSign uP.2.secIKAsign (encodeEC spkPk) rSpk
              let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
              let pqspkSig := P.sigSign uP.2.secIKAsign (encodeKEM pqspkPk) rPq
              let bEntry : SpkBundleEntry := {
                spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
                pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
              let dst' : DefState S := { dst with spkBundles := ((u.val, j.val), bEntry) :: dst.spkBundles }
              let out : KeyIndResponse := .bundleResp {
                ikB := uP.2.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
                opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
              fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
                fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
                  if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
                  else k out (assembleState secb dst' prfMap randMap)) =ᵈ
            (coinsComp >>= fun (spkSk, rSpk, rPq) =>
              let spkPk := P.x25519Base spkSk
              let spkSig := P.sigSign uP.2.secIKAsign (encodeEC spkPk) rSpk
              let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
              let pqspkSig := P.sigSign uP.2.secIKAsign (encodeKEM pqspkPk) rPq
              let bEntry : SpkBundleEntry := {
                spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
                pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
              let dst' : DefState S := { dst with spkBundles := ((u.val, j.val), bEntry) :: dst.spkBundles }
              let out : KeyIndResponse := .bundleResp {
                ikB := uP.2.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
                opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
              if isDeadDef P tbl dst' then pure none else fill secb dst' >>= k out) := by
          refine evalDistEq_bind_right_of_mem_support _ fun c _ => ?_
          rcases c with ⟨spkSk, rSpk, rPq⟩
          let spkPk := P.x25519Base spkSk
          let spkSig := P.sigSign uP.2.secIKAsign (encodeEC spkPk) rSpk
          let (pqspkPk, pqspkSk) := tbl.kemKeys (spkFlatIdx S u j)
          let pqspkSig := P.sigSign uP.2.secIKAsign (encodeKEM pqspkPk) rPq
          let bEntry : SpkBundleEntry := {
            spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
            pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
          let dst' : DefState S := { dst with spkBundles := ((u.val, j.val), bEntry) :: dst.spkBundles }
          let out : KeyIndResponse := .bundleResp {
            ikB := uP.2.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
            opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
          exact fill_commute_meta_det P tbl secb dst dst' out hAlive ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k
        refine (hLhsEq.trans hMid).trans ?_
        simp only [coinsComp, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
          hA, Bool.false_eq_true, ↓reduceIte, hP]
        rfl
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hA, ↓reduceIte]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      simp only [assembleState, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, hA, ↓reduceIte]
      rfl
  | genOPK u j o =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    cases hA : dst.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · have hLhsSwap :
          (fill secb dst >>= fun pst =>
            (liftKeyIndToPrf (pqxdhKeyIndImpl false S P (.genOPK u j o))).run pst >>=
              fun (out, pst') => if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
          (sampleScalar32 >>= fun opkSk =>
            let opkPk := P.x25519Base opkSk
            let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
            let dst' : DefState S := { dst with opkEntries := ((u.val, j.val, o.val), oEntry) :: dst.opkEntries }
            fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
              fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
                if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
                else k (.pkResp opkPk) (assembleState secb dst' prfMap randMap)) := by
        have hSwap :
            (fill secb dst >>= fun pst =>
              sampleScalar32 >>= fun opkSk =>
                let opkPk := P.x25519Base opkSk
                let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
                let pst' : HndlPrfState S := { pst with
                  base := { pst.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: pst.base.opkEntries } }
                if isDeadReal P tbl pst'.base then pure none else k (.pkResp opkPk) pst') =ᵈ
            (sampleScalar32 >>= fun opkSk =>
              fill secb dst >>= fun pst =>
                let opkPk := P.x25519Base opkSk
                let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
                let pst' : HndlPrfState S := { pst with
                  base := { pst.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: pst.base.opkEntries } }
                if isDeadReal P tbl pst'.base then pure none else k (.pkResp opkPk) pst') :=
          evalDistEq_bind_bind_swap (fill secb dst) sampleScalar32 _
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hSwap.trans ?_)
        · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          simp only [liftKeyIndToPrf, pqxdhKeyIndImpl, assembleState, StateT.run_bind,
            StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
            bind_assoc, pure_bind, hA, Bool.false_eq_true, ↓reduceIte]; rfl
        · refine evalDistEq_bind_right_of_mem_support _ fun opkSk _ => ?_
          unfold fill; simp only [bind_assoc, pure_bind]; rfl
      refine (by exact hLhsSwap : _ =ᵈ _).trans ?_
      simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, hA, Bool.false_eq_true, ↓reduceIte]
      refine evalDistEq_bind_right_of_mem_support _ fun opkSk _ => ?_
      let opkPk := P.x25519Base opkSk
      let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      let dst' : DefState S := { dst with opkEntries := ((u.val, j.val, o.val), oEntry) :: dst.opkEntries }
      exact fill_commute_meta_det P tbl secb dst dst' (.pkResp opkPk)
        hAlive ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hA, ↓reduceIte]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      simp only [assembleState, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, hA, ↓reduceIte]
      rfl
  | initiateOPK u i bundle =>
    dsimp only [hndlPrfHybridImpl, hndlDeferredImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hN : bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact fill_commute_initiate P tbl hWf hVal hNoPk secb dst hInv hAlive
        (.sendOPK u i) u (sendOpkFlatIdx S u i) rfl bundle
        (fun hp => by
          refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk (.initiateOPK u i bundle) dst hInv ?_
          dsimp only [hndlDeferredImpl]; simp [hN, hp]) k
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact hNoneRet
  | initiateNoOPK u i bundle =>
    dsimp only [hndlPrfHybridImpl, hndlDeferredImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hS : bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact fill_commute_initiate P tbl hWf hVal hNoPk secb dst hInv hAlive
        (.sendNoOPK u i) u (sendNoOpkFlatIdx S u i) rfl bundle
        (fun hp => by
          refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk (.initiateNoOPK u i bundle) dst hInv ?_
          dsimp only [hndlDeferredImpl]; simp [hS, hp]) k
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact hNoneRet
  | acceptOPK kB j o hdr =>
    dsimp only [hndlPrfHybridImpl, hndlDeferredImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact hNoneRet
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : dst.usedRecvOPK.contains (kB.val, j.val, o.val)
      · cases h3 : koskSenderOk P dst.principals dst.advKeys hdr.ikAPk
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, StateT.run_pure,
            pure_bind]
          refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
          unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          simp only [assembleState, h2, h3, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
            StateT.run_pure, pure_bind]; rfl
        · cases hP : dst.principals.find? (fun (idx, _) => idx == kB.val) with
          | none =>
            simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_pure,
              pure_bind]
            refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
            unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
            rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
            simp only [assembleState, h2, h3, hP, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
              StateT.run_pure, pure_bind]; rfl
          | some kP =>
            cases hB : dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none =>
              simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                StateT.run_pure, pure_bind]
              refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
              unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
              rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
              simp only [assembleState, h2, h3, hP, hB, Bool.false_eq_true, Bool.not_true,
                ↓reduceIte, StateT.run_pure, pure_bind]; rfl
            | some bP =>
              cases hO : dst.opkEntries.find? (fun (idx, _) => idx == (kB.val, j.val, o.val)) with
              | none =>
                simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                  StateT.run_pure, pure_bind]
                refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
                unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                simp only [assembleState, h2, h3, hP, hB, hO, Bool.false_eq_true, Bool.not_true,
                  ↓reduceIte, StateT.run_pure, pure_bind]; rfl
              | some oP =>
                cases hC : oP.2.consumed
                · cases hPre : acceptKeysPreChecks P {
                      ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                      spkBPk := bP.2.spkPk, opkBSk? := some oP.2.opkSk, pqspkBSk := bP.2.pqspkSk,
                      pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                      replayOk := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                        kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
                  · simp only [hC, hPre, Bool.false_eq_true, Bool.not_true,
                      Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
                    refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
                    unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                    rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                    simp only [assembleState, h2, h3, hP, hB, hO, hC, hPre, Bool.false_eq_true,
                      Bool.not_true, Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
                  · let opkEntries' := dst.opkEntries.map (fun (idx, e) =>
                      if idx == (kB.val, j.val, o.val) then (idx, { e with consumed := true })
                      else (idx, e))
                    let usedOpk' := (kB.val, j.val, o.val) :: dst.usedRecvOPK
                    let seen' := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                      kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2
                    let dhPfx := buildDhPrefix (P.x25519 bP.2.spkSk hdr.ikAPk)
                      (P.x25519 kP.2.secIKA0 hdr.ekAPk) (P.x25519 bP.2.spkSk hdr.ekAPk)
                      (some (P.x25519 oP.2.opkSk hdr.ekAPk))
                    cases hSlotF : findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                    | some s =>
                      let tNew : Tag := ((pairFlatIdx S (spkFlatIdx S kB j) s).val, dhPfx)
                      have hlt : (pairFlatIdx S (spkFlatIdx S kB j) s).val < S.N_spk_tot * S.N_send_tot :=
                        (pairFlatIdx S (spkFlatIdx S kB j) s).isLt
                      have hTail := fill_commute_accept_tail P tbl secb dst hInv
                        (.recvOPK kB j o) kP.2.ikAPk bP.2.spkPk (some oP.2.opkPk) bP.2.pqspkPk hdr
                        opkEntries' usedOpk' dst.usedRecvNoOPK seen' default (some tNew)
                        (fun t hEq hFP hAlivePost => by
                          cases Option.some.inj hEq
                          obtain ⟨resE0, hResE0⟩ := support_evalPrfCache_nonempty dst.exposed tNew
                          have hInv0 : DefInv S P tbl { dst with
                              opkEntries := opkEntries', usedRecvOPK := usedOpk',
                              seenKyberBaseKeys := seen',
                              respSessions := ({
                                sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                                opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                                senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
                                detKeyReal := default, tag? := some tNew, randId :=
                                  (match dst.sessions.find? (fun s => defPartner P s {
                                    sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                                    opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                                    senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
                                    detKeyReal := default, tag? := some tNew, randId := 0,
                                    tested := false, revealed := false }) with
                                   | some s => s.randId | none => dst.nextRid),
                                tested := false, revealed := false } : DefRespEntry S) :: dst.respSessions,
                              nextRid := (match dst.sessions.find? (fun s => defPartner P s {
                                    sid := .recvOPK kB j o, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                                    opkPk? := some oP.2.opkPk, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                                    senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
                                    detKeyReal := default, tag? := some tNew, randId := 0,
                                    tested := false, revealed := false }) with
                                   | some _ => dst.nextRid | none => dst.nextRid + 1),
                              prfTags := addTag dst.prfTags tNew,
                              exposed := resE0.2 } := by
                            refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                              (.acceptOPK kB j o hdr) dst hInv (p := (.drKeyResp resE0.1, _)) ?_
                            dsimp only [hndlDeferredImpl]
                            simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift,
                              monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                              h1, h2, h3, hP, hB, hO, hC, hPre, hSlotF, hFP, Bool.false_eq_true,
                              Bool.not_true, ↓reduceIte, mem_support_bind_iff, mem_support_pure_iff]
                            refine ⟨resE0, hResE0, ?_⟩
                            cases dst.sessions.find? (fun s => defPartner P s _) <;> rfl
                          have hExpSome0 : (resE0.2.find? (fun p => p.1 == tNew)).isSome = true := by
                            unfold evalPrfCache at hResE0
                            cases hF : dst.exposed.find? (fun p => p.1 == tNew) with
                            | some p => simp only [hF, mem_support_pure_iff] at hResE0; rw [hResE0]; simp [hF]
                            | none =>
                              simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at hResE0
                              rcases hResE0 with ⟨dk, _, hEq'⟩; rw [hEq']; simp
                          exact tested_find?_none_of_alive_expose hWf hVal hNoPk hInv0 hAlivePost hExpSome0) k
                      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hTail.trans ?_)
                      · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                        simp only [assembleState, h2, h3, hP, hB, hO, hC, hPre, hlt,
                          Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
                          StateT.run_monadLift, monadLift_self, StateT.run_set, 
                          bind_assoc, pure_bind]
                        refine evalDistEq_bind_right_of_mem_support _ fun resP _ =>
                          evalDistEq_bind_right_of_mem_support _ fun stR _ => ?_
                        cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                          (simp only [StateT.run_pure, pure_bind]; rfl)
                      · simp only [hC, hPre, Bool.false_eq_true,
                          Bool.not_true, ↓reduceIte]
                        cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                          (simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                            StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]; rfl)
                    | none =>
                      cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                      | none =>
                        simp only [hC, hPre, hDec, Bool.false_eq_true,
                          Bool.not_true, ↓reduceIte, StateT.run_pure, pure_bind]
                        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
                        unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                        simp only [assembleState, h2, h3, hP, hB, hO, hC, hPre, hDec,
                          Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_pure, pure_bind]
                        rfl
                      | some ss =>
                        have hTail := fill_commute_accept_tail P tbl secb dst hInv
                          (.recvOPK kB j o) kP.2.ikAPk bP.2.spkPk (some oP.2.opkPk) bP.2.pqspkPk hdr
                          opkEntries' usedOpk' dst.usedRecvNoOPK seen'
                          (P.hkdfDerive96 (dhPfx ++ ss)) none
                          (fun _ h => by cases h) k
                        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hTail.trans ?_)
                        · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                          simp only [assembleState, h2, h3, hP, hB, hO, hC, hPre, hDec,
                            Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
                            StateT.run_monadLift, monadLift_self, StateT.run_set, 
                            bind_assoc, pure_bind]
                          refine evalDistEq_bind_right_of_mem_support _ fun stR _ => ?_
                          cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                            (simp only [StateT.run_pure, pure_bind]; rfl)
                        · simp only [hC, hPre, hDec, Bool.false_eq_true,
                            Bool.not_true, ↓reduceIte, 
                            pure_bind]
                          cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                            (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                              pure_bind]; rfl)
                · simp only [hC, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                    StateT.run_pure, pure_bind]
                  refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
                  unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                  rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                  simp only [assembleState, h2, h3, hP, hB, hO, hC, Bool.false_eq_true,
                    Bool.not_true, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
        unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
        simp only [assembleState, h2, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
  | acceptNoOPK kB j l hdr =>
    dsimp only [hndlPrfHybridImpl, hndlDeferredImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases h1 : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
        hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact hNoneRet
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h2 : dst.usedRecvNoOPK.contains (kB.val, j.val, l.val)
      · cases h3 : koskSenderOk P dst.principals dst.advKeys hdr.ikAPk
        · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, StateT.run_pure,
            pure_bind]
          refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
          unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          simp only [assembleState, h2, h3, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
            StateT.run_pure, pure_bind]; rfl
        · cases hP : dst.principals.find? (fun (idx, _) => idx == kB.val) with
          | none =>
            simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_pure,
              pure_bind]
            refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
            unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
            rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
            simp only [assembleState, h2, h3, hP, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
              StateT.run_pure, pure_bind]; rfl
          | some kP =>
            cases hB : dst.spkBundles.find? (fun (idx, _) => idx == (kB.val, j.val)) with
            | none =>
              simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte,
                StateT.run_pure, pure_bind]
              refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
              unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
              rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
              simp only [assembleState, h2, h3, hP, hB, Bool.false_eq_true, Bool.not_true,
                ↓reduceIte, StateT.run_pure, pure_bind]; rfl
            | some bP =>
              cases hPre : acceptKeysPreChecks P {
                  ikBSk := kP.2.secIKA0, ikBPk := kP.2.ikAPk, spkBSk := bP.2.spkSk,
                  spkBPk := bP.2.spkPk, opkBSk? := none, pqspkBSk := bP.2.pqspkSk,
                  pqspkBPk := bP.2.pqspkPk, trustedPeer := true,
                  replayOk := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                    kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).1, hdr := hdr }
              · simp only [hPre, Bool.false_eq_true, Bool.not_true,
                  Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
                refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
                unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                simp only [assembleState, h2, h3, hP, hB, hPre, Bool.false_eq_true, Bool.not_true,
                  Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
              · let usedNoOpk' := (kB.val, j.val, l.val) :: dst.usedRecvNoOPK
                let seen' := (checkAndMarkKyberBaseKeySeen dst.seenKyberBaseKeys
                  kB.val hdr.pqspkId hdr.spkId hdr.ekAPk).2
                let dhPfx := buildDhPrefix (P.x25519 bP.2.spkSk hdr.ikAPk)
                  (P.x25519 kP.2.secIKA0 hdr.ekAPk) (P.x25519 bP.2.spkSk hdr.ekAPk) none
                cases hSlotF : findHonestCtSlot S P tbl (spkFlatIdx S kB j) hdr.kemCt with
                | some s =>
                  let tNew : Tag := ((pairFlatIdx S (spkFlatIdx S kB j) s).val, dhPfx)
                  have hlt : (pairFlatIdx S (spkFlatIdx S kB j) s).val < S.N_spk_tot * S.N_send_tot :=
                    (pairFlatIdx S (spkFlatIdx S kB j) s).isLt
                  have hTail := fill_commute_accept_tail P tbl secb dst hInv
                    (.recvNoOPK kB j l) kP.2.ikAPk bP.2.spkPk none bP.2.pqspkPk hdr
                    dst.opkEntries dst.usedRecvOPK usedNoOpk' seen' default (some tNew)
                    (fun t hEq hFP hAlivePost => by
                      cases Option.some.inj hEq
                      obtain ⟨resE0, hResE0⟩ := support_evalPrfCache_nonempty dst.exposed tNew
                      have hInv0 : DefInv S P tbl { dst with
                          usedRecvNoOPK := usedNoOpk', seenKyberBaseKeys := seen',
                          respSessions := ({
                            sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                            opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                            senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
                            detKeyReal := default, tag? := some tNew, randId :=
                              (match dst.sessions.find? (fun s => defPartner P s {
                                sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                                opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                                senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
                                detKeyReal := default, tag? := some tNew, randId := 0,
                                tested := false, revealed := false }) with
                               | some s => s.randId | none => dst.nextRid),
                            tested := false, revealed := false } : DefRespEntry S) :: dst.respSessions,
                          nextRid := (match dst.sessions.find? (fun s => defPartner P s {
                                sid := .recvNoOPK kB j l, respIkPk := kP.2.ikAPk, spkPk := bP.2.spkPk,
                                opkPk? := none, pqspkPk := bP.2.pqspkPk, hdr := hdr,
                                senderHonest := (findHonestPrincipal P dst.principals hdr.ikAPk).isSome,
                                detKeyReal := default, tag? := some tNew, randId := 0,
                                tested := false, revealed := false }) with
                               | some _ => dst.nextRid | none => dst.nextRid + 1),
                          prfTags := addTag dst.prfTags tNew,
                          exposed := resE0.2 } := by
                        refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                          (.acceptNoOPK kB j l hdr) dst hInv (p := (.drKeyResp resE0.1, _)) ?_
                        dsimp only [hndlDeferredImpl]
                        simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift,
                          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                          h1, h2, h3, hP, hB, hPre, hSlotF, hFP, Bool.false_eq_true,
                          Bool.not_true, ↓reduceIte, mem_support_bind_iff, mem_support_pure_iff]
                        refine ⟨resE0, hResE0, ?_⟩
                        cases dst.sessions.find? (fun s => defPartner P s _) <;> rfl
                      have hExpSome0 : (resE0.2.find? (fun p => p.1 == tNew)).isSome = true := by
                        unfold evalPrfCache at hResE0
                        cases hF : dst.exposed.find? (fun p => p.1 == tNew) with
                        | some p => simp only [hF, mem_support_pure_iff] at hResE0; rw [hResE0]; simp [hF]
                        | none =>
                          simp only [hF, mem_support_bind_iff, mem_support_pure_iff] at hResE0
                          rcases hResE0 with ⟨dk, _, hEq'⟩; rw [hEq']; simp
                      exact tested_find?_none_of_alive_expose hWf hVal hNoPk hInv0 hAlivePost hExpSome0) k
                  refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hTail.trans ?_)
                  · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                    rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                    simp only [assembleState, h2, h3, hP, hB, hPre, hlt,
                      Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
                      StateT.run_monadLift, monadLift_self, StateT.run_set, 
                      bind_assoc, pure_bind]
                    refine evalDistEq_bind_right_of_mem_support _ fun resP _ =>
                      evalDistEq_bind_right_of_mem_support _ fun stR _ => ?_
                    cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                      (simp only [StateT.run_pure, pure_bind]; rfl)
                  · simp only [hPre, Bool.false_eq_true, Bool.not_true,
                      ↓reduceIte]
                    cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                      (simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
                        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]; rfl)
                | none =>
                  cases hDec : P.kemDecaps bP.2.pqspkSk hdr.kemCt with
                  | none =>
                    simp only [hPre, hDec, Bool.false_eq_true,
                      Bool.not_true, ↓reduceIte, StateT.run_pure, pure_bind]
                    refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
                    unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                    rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                    simp only [assembleState, h2, h3, hP, hB, hPre, hDec,
                      Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_pure, pure_bind]
                    rfl
                  | some ss =>
                    have hTail := fill_commute_accept_tail P tbl secb dst hInv
                      (.recvNoOPK kB j l) kP.2.ikAPk bP.2.spkPk none bP.2.pqspkPk hdr
                      dst.opkEntries dst.usedRecvOPK usedNoOpk' seen'
                      (P.hkdfDerive96 (dhPfx ++ ss)) none
                      (fun _ h => by cases h) k
                    refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hTail.trans ?_)
                    · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
                      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
                      simp only [assembleState, h2, h3, hP, hB, hPre, hDec,
                        Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
                        StateT.run_monadLift, monadLift_self, StateT.run_set, 
                        bind_assoc, pure_bind]
                      refine evalDistEq_bind_right_of_mem_support _ fun stR _ => ?_
                      cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                        (simp only [StateT.run_pure, pure_bind]; rfl)
                    · simp only [hPre, hDec, Bool.false_eq_true,
                        Bool.not_true, ↓reduceIte, 
                        pure_bind]
                      cases findHonestPrincipal P dst.principals hdr.ikAPk <;>
                        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                          pure_bind]; rfl)
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
        unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
        simp only [assembleState, h2, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
  | testSession sid =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    cases hTest : isDefTestable dst sid
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
        hTest, Bool.not_false, ↓reduceIte]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      simp only [StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, pure_bind,
        isKeyIndSessionTestable_assemble, hTest, Bool.not_false, ↓reduceIte]; rfl
    · cases h1 : dst.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        have hTI := fill_commute_test_init P tbl hWf hVal hNoPk hNoCt secb dst hInv hAlive
          sid e h1
          (fun tested' hT => by
            cases hET : e.tag? with
            | none =>
              simp only [hET] at hT; subst hT
              refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                (.testSession sid) dst hInv (p := (.drKeyResp e.detKeyReal, _)) ?_
              dsimp only [hndlDeferredImpl]; simp [hTest, h1, hET]
            | some t =>
              simp only [hET] at hT
              rcases hT with ⟨dkOut, hMemT⟩
              refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                (.testSession sid) dst hInv (p := (.drKeyResp dkOut, _)) ?_
              dsimp only [hndlDeferredImpl]
              simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
                StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, hET,
                mem_support_bind_iff, mem_support_pure_iff]
              exact ⟨(dkOut, tested'), hMemT, rfl⟩) k
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hTI.trans ?_)
        · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
            StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
            isKeyIndSessionTestable_assemble, hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          dsimp only [assembleState]
          rw [find?_map_assembleInit, h1]
          simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          cases secb <;> rfl
        · simp only [StateT.run_bind, StateT.run_get, 
            pure_bind,
            hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1]
          cases e.tag? <;>
            (simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind]; rfl)
      | none =>
        cases h2 : dst.respSessions.find? (fun r => r.sid == sid) with
        | none =>
          simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind,
            hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2]
          refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
          unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          simp only [StateT.run_monadLift, monadLift_self,
            StateT.run_set, bind_assoc, pure_bind,
            isKeyIndSessionTestable_assemble, hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          dsimp only [assembleState]
          rw [find?_map_assembleInit, h1, find?_map_assembleResp, h2]
          simp only [Option.map_none, StateT.run_pure, pure_bind]; rfl
        | some r =>
          have hTR := fill_commute_test_resp P tbl hWf hVal hNoPk hNoCt secb dst hInv hAlive
            sid r h2
            (fun tested' hT => by
              cases hRT : r.tag? with
              | none =>
                simp only [hRT] at hT; subst hT
                refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                  (.testSession sid) dst hInv (p := (.drKeyResp r.detKeyReal, _)) ?_
                dsimp only [hndlDeferredImpl]; simp [hTest, h1, h2, hRT]
              | some t =>
                simp only [hRT] at hT
                rcases hT with ⟨dkOut, hMemT⟩
                refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                  (.testSession sid) dst hInv (p := (.drKeyResp dkOut, _)) ?_
                dsimp only [hndlDeferredImpl]
                simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
                  StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                  hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2, hRT,
                  mem_support_bind_iff, mem_support_pure_iff]
                exact ⟨(dkOut, tested'), hMemT, rfl⟩) k
          refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans (hTR.trans ?_)
          · unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
            rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
            simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
              StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
              isKeyIndSessionTestable_assemble, hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            dsimp only [assembleState]
            rw [find?_map_assembleInit, h1, find?_map_assembleResp, h2]
            simp only [Option.map_none, Option.map_some, StateT.run_bind, StateT.run_set,
              StateT.run_pure, pure_bind]
            cases secb <;> rfl
          · simp only [StateT.run_bind, StateT.run_get, 
              pure_bind,
              hTest, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1, h2]
            cases r.tag? <;>
              (simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                StateT.run_pure, bind_assoc, pure_bind]; rfl)
  | revealSessionKey sid =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    cases h1 : dst.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      cases hT : e.tested
      · let sessions' := dst.sessions.map (fun s => if s.sid == sid then { s with revealed := true } else s)
        let dstBase : DefState S := { dst with sessions := sessions' }
        have hMapEq : ∀ prfMap randMap,
            (dst.sessions.map (assembleInit prfMap randMap)).map
              (fun s => if s.sid == sid then { s with revealed := true } else s) =
            sessions'.map (assembleInit prfMap randMap) := by
          intro prfMap randMap
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun s _ => ?_
          simp only [Function.comp_apply]
          by_cases h : (s.sid == sid) = true <;> simp [h, assembleInit]
        have hRKSame : ∀ exposed', randKnown secb { dstBase with exposed := exposed' } = randKnown secb dst := by
          intro exposed'
          cases secb
          · simp only [randKnown, Bool.false_eq_true, ↓reduceIte]
            unfold randKnownFalse dstBase sessions'
            congr 1
            rw [List.filterMap_map]
            congr 1; funext s
            simp only [Function.comp_apply]
            by_cases h : (s.sid == sid) = true <;> simp [h]
          · rfl
        have hRev := fill_commute_reveal_state P tbl hWf hVal hNoPk secb dst dstBase hInv
          e.detKeyReal e.tag?
          (fun t ht => hInv.init_tag_mem e (List.mem_of_find?_eq_some h1) t ht)
          ⟨rfl, rfl, rfl, rfl, hRKSame⟩
          (fun exposed' hE => by
            cases hET : e.tag? with
            | none =>
              simp only [hET] at hE; subst hE
              refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                (.revealSessionKey sid) dst hInv (p := (.drKeyResp e.detKeyReal, _)) ?_
              dsimp only [hndlDeferredImpl]; simp [h1, hT, hET, dstBase, sessions']
            | some t =>
              simp only [hET] at hE
              rcases hE with ⟨dkOut, hMemE⟩
              refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                (.revealSessionKey sid) dst hInv (p := (.drKeyResp dkOut, _)) ?_
              dsimp only [hndlDeferredImpl]
              simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
                StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                h1, hT, Bool.false_eq_true, ↓reduceIte, hET, mem_support_bind_iff, mem_support_pure_iff]
              exact ⟨(dkOut, exposed'), hMemE, rfl⟩) k
        refine (by
          unfold fill; simp only [bind_assoc, pure_bind]
          refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
            evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
          simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
            StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          have hFindA : (assembleState secb dst prfMap randMap).base.sessions.find? (fun x => x.sid == sid) =
              some (assembleInit prfMap randMap e) := by
            unfold assembleState; dsimp only; rw [find?_map_assembleInit, h1]; rfl
          rw [hFindA]
          simp only [assembleInit, hT, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          have hStEq :
              ({ base := { (assembleState secb dst prfMap randMap).base with
                   sessions := (assembleState secb dst prfMap randMap).base.sessions.map
                     (fun s => if s.sid == sid then { s with revealed := true } else s) }
                 prfCache := (assembleState secb dst prfMap randMap).prfCache } : HndlPrfState S) =
              assembleState secb dstBase prfMap randMap := by
            unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
          have hBaseEq :
              ({ (assembleState secb dst prfMap randMap).base with
                 sessions := (assembleState secb dst prfMap randMap).base.sessions.map
                   (fun s => if s.sid == sid then { s with revealed := true } else s) } : KeyIndState S) =
              (assembleState secb dstBase prfMap randMap).base := by
            unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
          rw [hStEq, hBaseEq]; rfl : _ =ᵈ _).trans (hRev.trans ?_)
        simp only [StateT.run_bind, StateT.run_get, 
          pure_bind, h1, hT, Bool.false_eq_true, ↓reduceIte]
        cases e.tag? <;>
          (simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind]; rfl)
      · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h1, hT, ↓reduceIte]
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
        unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
        simp only [StateT.run_monadLift, monadLift_self,
          StateT.run_set, bind_assoc, pure_bind]
        dsimp only [assembleState]
        rw [find?_map_assembleInit, h1]
        simp only [Option.map_some, assembleInit, hT, ↓reduceIte, StateT.run_pure, pure_bind]; rfl
    | none =>
      cases h2 : dst.respSessions.find? (fun r => r.sid == sid) with
      | none =>
        simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h1, h2]
        refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
        unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
        rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
        simp only [StateT.run_monadLift, monadLift_self,
          StateT.run_set, bind_assoc, pure_bind]
        dsimp only [assembleState]
        rw [find?_map_assembleInit, h1, find?_map_assembleResp, h2]
        simp only [Option.map_none, StateT.run_pure, pure_bind]; rfl
      | some r =>
        cases hT : r.tested
        · let resp' := dst.respSessions.map (fun x => if x.sid == sid then { x with revealed := true } else x)
          let dstBase : DefState S := { dst with respSessions := resp' }
          have hMapEq : ∀ prfMap randMap,
              (dst.respSessions.map (assembleResp prfMap randMap)).map
                (fun x => if x.sid == sid then { x with revealed := true } else x) =
              resp'.map (assembleResp prfMap randMap) := by
            intro prfMap randMap
            rw [List.map_map, List.map_map]
            refine List.map_congr_left fun x _ => ?_
            simp only [Function.comp_apply]
            by_cases h : (x.sid == sid) = true <;> simp [h, assembleResp]
          have hRKSame : ∀ exposed', randKnown secb { dstBase with exposed := exposed' } = randKnown secb dst := by
            intro exposed'
            cases secb
            · simp only [randKnown, Bool.false_eq_true, ↓reduceIte]
              unfold randKnownFalse dstBase resp'
              congr 1
              rw [List.filterMap_map]
              congr 1; funext x
              simp only [Function.comp_apply]
              by_cases h : (x.sid == sid) = true <;> simp [h]
            · rfl
          have hRev := fill_commute_reveal_state P tbl hWf hVal hNoPk secb dst dstBase hInv
            r.detKeyReal r.tag?
            (fun t ht => hInv.resp_tag_mem r (List.mem_of_find?_eq_some h2) t ht)
            ⟨rfl, rfl, rfl, rfl, hRKSame⟩
            (fun exposed' hE => by
              cases hRT : r.tag? with
              | none =>
                simp only [hRT] at hE; subst hE
                refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                  (.revealSessionKey sid) dst hInv (p := (.drKeyResp r.detKeyReal, _)) ?_
                dsimp only [hndlDeferredImpl]; simp [h1, h2, hT, hRT, dstBase, resp']
              | some t =>
                simp only [hRT] at hE
                rcases hE with ⟨dkOut, hMemE⟩
                refine hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk
                  (.revealSessionKey sid) dst hInv (p := (.drKeyResp dkOut, _)) ?_
                dsimp only [hndlDeferredImpl]
                simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
                  StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
                  h1, h2, hT, Bool.false_eq_true, ↓reduceIte, hRT,
                  mem_support_bind_iff, mem_support_pure_iff]
                exact ⟨(dkOut, exposed'), hMemE, rfl⟩) k
          refine (by
            unfold fill; simp only [bind_assoc, pure_bind]
            refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
              evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
            simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
              StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            have hFind1 : (assembleState secb dst prfMap randMap).base.sessions.find? (fun x => x.sid == sid) = none := by
              unfold assembleState; dsimp only; rw [find?_map_assembleInit, h1]; rfl
            have hFind2 : (assembleState secb dst prfMap randMap).base.respSessions.find? (fun x => x.sid == sid) =
                some (assembleResp prfMap randMap r) := by
              unfold assembleState; dsimp only; rw [find?_map_assembleResp, h2]; rfl
            rw [hFind1, hFind2]
            simp only [assembleResp, hT, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
            have hStEq :
                ({ base := { (assembleState secb dst prfMap randMap).base with
                     respSessions := (assembleState secb dst prfMap randMap).base.respSessions.map
                       (fun x => if x.sid == sid then { x with revealed := true } else x) }
                   prfCache := (assembleState secb dst prfMap randMap).prfCache } : HndlPrfState S) =
                assembleState secb dstBase prfMap randMap := by
              unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
            have hBaseEq :
                ({ (assembleState secb dst prfMap randMap).base with
                   respSessions := (assembleState secb dst prfMap randMap).base.respSessions.map
                     (fun x => if x.sid == sid then { x with revealed := true } else x) } : KeyIndState S) =
                (assembleState secb dstBase prfMap randMap).base := by
              unfold assembleState dstBase; dsimp only; rw [hMapEq prfMap randMap]
            rw [hStEq, hBaseEq]; rfl : _ =ᵈ _).trans (hRev.trans ?_)
          simp only [StateT.run_bind, StateT.run_get, 
            pure_bind, h1, h2, hT,
            Bool.false_eq_true, ↓reduceIte]
          cases r.tag? <;>
            (simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
              StateT.run_pure, bind_assoc, pure_bind]; rfl)
        · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h1, h2, hT,
            ↓reduceIte]
          refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
          unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
          rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
          simp only [StateT.run_monadLift, monadLift_self,
            StateT.run_set, bind_assoc, pure_bind]
          dsimp only [assembleState]
          rw [find?_map_assembleInit, h1, find?_map_assembleResp, h2]
          simp only [Option.map_none, Option.map_some, assembleResp, hT, ↓reduceIte,
            StateT.run_pure, pure_bind]; rfl
  | revealSpkSk u j =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    cases hF : dst.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none =>
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hF]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      simp only [assembleState, hF, StateT.run_pure]; rfl
    | some pB =>
      let dst' : DefState S := { dst with
        spkBundles := dst.spkBundles.map (fun (idx, b) =>
          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) }
      simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, hF]
      have hLhs :
          (fill secb dst >>= fun pst =>
            (liftKeyIndToPrf (pqxdhKeyIndImpl false S P (.revealSpkSk u j))).run pst >>=
              fun (out, pst') => if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
          (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
            fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
              if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
              else k (.spkSkResp pB.2.spkSk) (assembleState secb dst' prfMap randMap)) := by
        unfold fill; simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
        simp only [liftKeyIndToPrf, pqxdhKeyIndImpl, assembleState, dst', hF, StateT.run_bind,
          StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind]
        rfl
      exact hLhs.trans (fill_commute_meta_det P tbl secb dst dst' (.spkSkResp pB.2.spkSk)
        hAlive ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k)
  | registerKey sk =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    cases hR : registerAdvKey P dst.advKeys sk with
    | none =>
      simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hR]
      refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans hNoneRet
      unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
      rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
      simp only [assembleState, hR, StateT.run_pure]; rfl
    | some pK =>
      let dst' : DefState S := { dst with advKeys := pK.2 }
      simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind, hR]
      have hLhs :
          (fill secb dst >>= fun pst =>
            (liftKeyIndToPrf (pqxdhKeyIndImpl false S P (.registerKey sk))).run pst >>=
              fun (out, pst') => if isDeadReal P tbl pst'.base then pure none else k out pst') =ᵈ
          (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
            fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
              if isDeadReal P tbl (assembleState secb dst' prfMap randMap).base then pure none
              else k (.pkResp pK.1) (assembleState secb dst' prfMap randMap)) := by
        unfold fill; simp only [bind_assoc, pure_bind]
        refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
          evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
        simp only [liftKeyIndToPrf, pqxdhKeyIndImpl, assembleState, dst', hR, StateT.run_bind,
          StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind]
        rfl
      exact hLhs.trans (fill_commute_meta_det P tbl secb dst dst' (.pkResp pK.1)
        hAlive ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k)
  | roQuery _ =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, pure_bind, Bool.not_false, ↓reduceIte]
    exact hNoneRet
  | revealDhSecrets =>
    dsimp only [hndlPrfHybridImpl, liftKeyIndToPrf, hndlKemHybridImpl, pqxdhKeyIndImpl,
      hndlDeferredImpl]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, pure_bind, Bool.false_eq_true, ↓reduceIte]
    have hOutEq : ∀ prfMap randMap,
        (dst.sessions.map (assembleInit prfMap randMap)).map (fun s => s.ekASk) =
        dst.sessions.map (fun s => s.ekASk) := by
      intro prfMap randMap; rw [List.map_map]; rfl
    let out : KeyIndResponse := .dhSecretsResp
      (dst.principals.map (fun (_, e) => e.secIKA0))
      (dst.spkBundles.map (fun (_, b) => b.spkSk))
      (dst.opkEntries.map (fun (_, o) => o.opkSk))
      (dst.sessions.map (fun s => s.ekASk))
    have hLhsEq :
        (fill secb dst >>= fun pst =>
          if isDeadReal P tbl pst.base then pure none
          else k (.dhSecretsResp
            (pst.base.principals.map (fun (_, e) => e.secIKA0))
            (pst.base.spkBundles.map (fun (_, b) => b.spkSk))
            (pst.base.opkEntries.map (fun (_, o) => o.opkSk))
            (pst.base.sessions.map (fun s => s.ekASk))) pst) =ᵈ
        (fillList (prfKnown secb dst) dst.prfTags >>= fun prfMap =>
          fillList (randKnown secb dst) (ridList dst.nextRid) >>= fun randMap =>
            if isDeadReal P tbl (assembleState secb dst prfMap randMap).base then pure none
            else k out (assembleState secb dst prfMap randMap)) := by
      unfold fill; simp only [bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun prfMap _ =>
        evalDistEq_bind_right_of_mem_support _ fun randMap _ => ?_
      dsimp only [assembleState]
      rw [hOutEq]
    exact hLhsEq.trans (fill_commute_meta_det P tbl secb dst dst out hAlive ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ k)

/-! ## 5. Full-game equivalence and `hop4_final_zero` -/

private theorem evalDistEq_simAbortReal_eq_simAbortDef {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hNoPk : hasPkCollision tbl = false) (hNoEk : hasEkCollision P tbl = false)
    (hNoCt : hasCtCollision P tbl = false) (secb : Bool)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (dst : DefState S)
    (hInv : DefInv S P tbl dst) (hAlive : isDeadDef P tbl dst = false) :
    (fill secb dst >>= fun pst => simAbortReal S P tbl oa pst) =ᵈ
      simAbortDef S P tbl oa dst := by
  induction oa using OracleComp.inductionOn generalizing dst with
  | pure b' =>
    unfold simAbortReal simAbortDef
    refine (evalDistEq_bind_right_of_mem_support _ fun pst hPst => ?_).trans
      (evalDistEq_bind_const (fill secb dst) _)
    unfold fill at hPst; simp only [mem_support_bind_iff, mem_support_pure_iff] at hPst
    rcases hPst with ⟨prfMap, _, randMap, _, rfl⟩
    rw [allTestedCleanHndl_assemble]; rfl
  | query_bind q k ih =>
    rcases q with uq | gq
    · change (fill secb dst >>= fun pst =>
          liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
            simAbortReal S P tbl (k u) pst) =ᵈ
        (liftM (OracleSpec.query (spec := unifSpec) uq) >>= fun u =>
          simAbortDef S P tbl (k u) dst)
      refine (evalDistEq_bind_bind_swap (fill secb dst)
        (liftM (OracleSpec.query (spec := unifSpec) uq)) _).trans ?_
      exact evalDistEq_bind_right_of_mem_support _ fun u _ => ih u dst hInv hAlive
    · change (fill secb dst >>= fun pst =>
          (hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl gq).run pst >>= fun (out, pst') =>
            if isDeadReal P tbl pst'.base then pure none
            else simAbortReal S P tbl (k out) pst') =ᵈ
        ((hndlDeferredImpl S P tbl gq).run dst >>= fun (out, dst') =>
          if isDeadDef P tbl dst' then pure none
          else simAbortDef S P tbl (k out) dst')
      refine (fill_step_commute P tbl hWf hVal hNoPk hNoEk hNoCt secb gq dst hInv hAlive
        (fun out pst' => simAbortReal S P tbl (k out) pst')).trans ?_
      refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
      cases hD' : isDeadDef P tbl p.2
      · simp only [hD', Bool.false_eq_true, ↓reduceIte]
        exact ih p.1 p.2 (hndlDeferredImpl_preserves_defInv P tbl hWf hNoPk hNoEk gq dst hInv hp) hD'
      · simp only [hD', ↓reduceIte]; rfl

private theorem evalDistEq_runFinalPrfOutcome_true_false {S : Setup} (P : Primitives)
    (tbl : HndlTables S) (hWf : CryptoWellFormedPrimitivesδ P) (hVal : ValidHndlTables S tbl)
    (hBad : badHndlTable P tbl = false) (A : KeyIndAdversary S) :
    runFinalPrfOutcome S P tbl A true =ᵈ runFinalPrfOutcome S P tbl A false := by
  obtain ⟨hNoPk, hNoEk, hNoCt⟩ := (badHndlTable_eq_false_iff P tbl).mp hBad
  have hFillEmpty : ∀ secb, fill secb (DefState.empty S) = pure (HndlPrfState.empty S secb) := by
    intro secb
    unfold fill DefState.empty fillList ridList assembleState HndlPrfState.empty KeyIndState.empty
    simp
  have hAlive0 : isDeadDef P tbl (DefState.empty S) = false := by
    simp [isDeadDef, DefState.empty]
  have hSim : ∀ secb,
      simAbortReal S P tbl A.run (HndlPrfState.empty S secb) =ᵈ
        simAbortDef S P tbl A.run (DefState.empty S) := by
    intro secb
    simpa only [hFillEmpty secb, pure_bind] using
      evalDistEq_simAbortReal_eq_simAbortDef P tbl hWf hVal hNoPk hNoEk hNoCt secb
        A.run (DefState.empty S) (defInv_empty S P tbl) hAlive0
  exact (evalDistEq_runFinalPrfOutcome_eq_simAbortReal P tbl hNoPk hNoCt A true).trans
    ((hSim true).trans ((hSim false).symm.trans
      (evalDistEq_runFinalPrfOutcome_eq_simAbortReal P tbl hNoPk hNoCt A false).symm))

private theorem evalDistEq_uniformBool_beq (b' : Bool) :
    (($ᵗ Bool : ProbComp Bool) >>= fun secb => pure (b' == secb)) =ᵈ ($ᵗ Bool : ProbComp Bool) :=
  Computational.Proofs.GameHop.Rnd.evalDistEq_uniformSample_return_of_bijective
    (f := fun secb => (b' == secb))
    ⟨fun a b h => by cases b' <;> cases a <;> cases b <;> simp_all,
     fun y => ⟨(b' == y), by cases b' <;> cases y <;> rfl⟩⟩

private theorem evalDistEq_hndlPrfHybridExpAt_uniformBool {S : Setup} (P : Primitives)
    (hWf : CryptoWellFormedPrimitivesδ P) (A : KeyIndAdversary S)
    {tbl : HndlTables S} (hMem : tbl ∈ support (sampleHndlTables S P)) :
    hndlPrfHybridExpAt S P (S.N_spk_tot * S.N_send_tot) A tbl =ᵈ ($ᵗ Bool : ProbComp Bool) := by
  unfold hndlPrfHybridExpAt
  cases hBad : badHndlTable P tbl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hVal : ValidHndlTables S tbl := validHndlTables_of_mem_support S P hWf.toWellFormedKemδ hMem
    have hRewrite :
        (($ᵗ Bool : ProbComp Bool) >>= fun secb =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HndlPrfState S) ProbComp) +
            hndlPrfHybridImpl S P (S.N_spk_tot * S.N_send_tot) tbl) A.run).run (HndlPrfState.empty S secb) >>=
            fun (b', finalSt) =>
              if !allTestedCleanHndl P finalSt.base then $ᵗ Bool else pure (b' == secb)) =
        (($ᵗ Bool : ProbComp Bool) >>= fun secb =>
          runFinalPrfOutcome S P tbl A secb >>= fun opt =>
            match opt with | none => $ᵗ Bool | some b' => pure (b' == secb)) := by
      congr 1; funext secb
      unfold runFinalPrfOutcome
      simp only [bind_assoc]
      congr 1; funext ⟨b', finalSt⟩
      cases allTestedCleanHndl P finalSt.base <;> simp
    rw [hRewrite]
    have hEqOut := evalDistEq_runFinalPrfOutcome_true_false P tbl hWf hVal hBad A
    have hIndep :
        (($ᵗ Bool : ProbComp Bool) >>= fun secb =>
          runFinalPrfOutcome S P tbl A secb >>= fun opt =>
            match opt with | none => $ᵗ Bool | some b' => pure (b' == secb)) =ᵈ
        (($ᵗ Bool : ProbComp Bool) >>= fun secb =>
          runFinalPrfOutcome S P tbl A true >>= fun opt =>
            match opt with | none => $ᵗ Bool | some b' => pure (b' == secb)) := by
      refine evalDistEq_bind_right_of_mem_support _ fun secb _ => ?_
      cases secb
      · exact hEqOut.symm.bind_left _
      · rfl
    refine hIndep.trans ((evalDistEq_bind_bind_swap ($ᵗ Bool) (runFinalPrfOutcome S P tbl A true) _).trans ?_)
    refine (evalDistEq_bind_right_of_mem_support _ fun opt _ => ?_).trans
      (evalDistEq_bind_const (runFinalPrfOutcome S P tbl A true) ($ᵗ Bool))
    cases opt with
    | none => exact evalDistEq_bind_const ($ᵗ Bool) ($ᵗ Bool)
    | some b' => exact evalDistEq_uniformBool_beq b'
  · simp only [↓reduceIte]; rfl

/-- **Hop 4 (final hybrid zero advantage):** in the final HKDF-PRF hybrid `F_M` (`M = N_spk_tot * N_send_tot`),
every honest session's handshake key is an independent uniform 96-byte key, so the adversary's
advantage (`boolBias`) is identically `0`. -/
theorem hop4_final_zero (S : Setup) (P : Primitives)
    (hWf : CryptoWellFormedPrimitivesδ P) (A : KeyIndAdversary S) :
    𝒟[hndlPrfHybridExp S P (S.N_spk_tot * S.N_send_tot) A].boolBias = 0 := by
  have hUnif : hndlPrfHybridExp S P (S.N_spk_tot * S.N_send_tot) A =ᵈ ($ᵗ Bool : ProbComp Bool) := by
    unfold hndlPrfHybridExp
    exact (evalDistEq_bind_right_of_mem_support _ fun tbl hMem =>
      evalDistEq_hndlPrfHybridExpAt_uniformBool P hWf A hMem).trans
      (evalDistEq_bind_const (sampleHndlTables S P) ($ᵗ Bool))
  rw [hUnif.evalDist_eq]
  unfold MeasureTheory.Measure.boolBias
  simp

end Computational.Proofs.Hndl.Pqxdh.Hop4FinalZero
