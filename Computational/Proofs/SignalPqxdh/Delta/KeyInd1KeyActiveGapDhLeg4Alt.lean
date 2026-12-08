/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyCD
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhPre -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs

/-!
# Active Creation-Order `GapDhWithSign` Leg `DH4` Bound

Proves `prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active`, bounding the `DH4` bad event at
OPK-initiator creation ordinal `sOpkOrd` and OPK creation ordinal `opkOrd` by `GapDhWithSignReal`
against `fgKeyInd1KeyGapDhActiveAdvAtOpk`.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (measure_ne_top)
open OracleSpec OracleComp
open SignalPqxdh (Setup Bytes OpkEntry PreKeyBundleInput SessionId KeyIndQuery KeyIndResponse
  KeyIndState KeyIndInitiatorEntry KeyIndAdversary QueryBudget BoundedAdv Primitives
  CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignReal activeOpkCount activeSendOpkCount
  sampleScalar32 pqxdhKeyIndImpl)
open SignalPqxdh.Security (opkSlotFlatIdx opkSlotFlatIdx_lt opkSlotFlatIdx_inj IsSendSessionId)
open SignalPqxdh.Security.FgGapDh (FgKeyIndSimState spkBundleFlatIdx initSessionSlotIdx)
open SignalPqxdh.Security.FgGapDh.Opk (opkFlatIdx noSpkIdx)
open SignalPqxdh.Security.FgGapDh1Key (FgKeyInd1KeySimState)
open Proofs.SignalPqxdh.Security.FgGapDh (KeyIndFgCutoffState initSessionSlotIdx_sendNoOPK_lt
  initSessionSlotIdx_inj_of_lt StateT_run_mk liftFgBase pqxdhKeyIndFgImpl pqxdhKeyIndFgPreImpl
  fgPreGenSPK fgPreInitiate mem_support_liftFgBase evalDist_bind_true_mono_of_support
  length_of_mem_support_sampleScalar32 eraseSessionEntryFg eraseSessionsFg any_sid_eraseSessionsFg
  fgRunInitiatePure fgKeyIndStepPure)
open Proofs.SignalPqxdh.Security.FgGapDh.Opk (eraseOpkEntryFg eraseOpkEntriesFg
  any_idx_eraseOpkEntriesFg eraseStateFgOpk spkBundleFlatIdx_ne_noSpkIdx opkTargetIsV deadDh4
  badKeyIndFgDh4At badKeyIndFgDh4At_eq_false_of_deadDh4 fgPreGenOPK fgSimInvDh4_terminal_le
  fgGenOPKPureOpk fgKeyIndStepPureOpk pureExtractCdh4FromAdvRoLog)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (runKeyIndFgSim1Key pqxdhKeyIndFgPreImpl1KeyOpk
  pqxdhKeyIndFgPreImpl1KeyOpk_preserves_deadDh4 fgInitPrin1KeyPure fgGenSPK1KeyPure
  fgKeyInd1KeyStepPureOpk fgKeyInd1KeySimImplOpk FgSimInvDh4_1Key fgSimInvDh4_1Key_empty
  fgStepCoupling_dh4_1Key)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (activeParamsDh4
  FgKeyInd1KeyActiveSimState optNatMatches_none fgKeyInd1KeyGapDhActiveAdvAtOpk)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhPre (opkSlotAtOrd
  isOpkInitSession opkSessions sessOpkSlotAtOrd badKeyIndFgDh4OrdAt ordLookup opkSlotAtOrd_eq
  sessOpkSlotAtOrd_eq ordLookup_of_ge ordLookup_cons_eq ordLookup_cons_of_lt ordLookup_mem_of_lt
  curOpkSlot curSessOpkSlot pqxdhKeyIndFgPreImpl1KeyOrdOpk
  evalDist_runKeyIndFgSim1Key_eq_preSample_ord_dh4)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs (fgInitPrin1KeyActivePure
  fgGenSpkActivePure fgGenSPK1KeyActivePure fgGenOPKActivePure fgInitiateActivePure
  fgKeyInd1KeyActiveStepPure fgKeyInd1KeyActiveSimImpl
  gapDhWithSignExp_fgKeyInd1KeyGapDhActiveAdvAtOpk_eq evalDist_simulateQ_le_of_step_or_dead_inv
  initSessionSlotIdx_lt_of_isSendSessionId mem_support_pqxdhKeyIndFgImpl_base
  fgPreInitiate_elim_sid fgPreInitPrin1Key_elim fgRunInitiateActivePure_eq_fgRunInitiatePure)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt

public section
/-! ## State bounds and dynamic slot retargeting -/

private def MiniValid (S : Setup) (st : KeyIndState S) : Prop :=
  (∀ kv ∈ st.opkEntries, kv.1.1 < S.N_id ∧ kv.1.2.1 < S.N_recv ∧ kv.1.2.2 < S.N_opk) ∧
  (∀ s ∈ st.sessions, IsSendSessionId S s.sid)

private theorem miniValid_empty (S : Setup) (secb : Bool) :
    MiniValid S (KeyIndFgCutoffState.empty S secb).base :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem miniValid_of_maps {S : Setup} {st1 st2 : KeyIndState S} (hV : MiniValid S st1)
    (hOpk : st2.opkEntries.map Prod.fst = st1.opkEntries.map Prod.fst)
    (hSess : st2.sessions.map KeyIndInitiatorEntry.sid = st1.sessions.map KeyIndInitiatorEntry.sid) :
    MiniValid S st2 := by
  refine ⟨fun kv hMem => ?_, fun s hMem => ?_⟩
  · rcases List.mem_map.mp (hOpk ▸ List.mem_map_of_mem hMem) with ⟨kv0, hMem0, hkEq⟩
    exact hkEq ▸ hV.1 kv0 hMem0
  · rcases List.mem_map.mp (hSess ▸ List.mem_map_of_mem hMem) with ⟨s0, hMem0, hsEq⟩
    exact hsEq ▸ hV.2 s0 hMem0

private theorem ordLookup_map_proj {α β γ : Type} (proj : β → γ) (f : α → β) (dflt : γ)
    (xs : List α) (ord : Nat) :
    ordLookup proj dflt (xs.map f) ord = ordLookup (proj ∘ f) dflt xs ord := by
  unfold ordLookup; rw [← List.map_reverse, List.getElem?_map]; cases xs.reverse[ord]? <;> rfl

private theorem opkSlotAtOrd_eq_of_map_fst {S : Setup} {st1 st2 : KeyIndState S} (opkOrd : Nat)
    (hOpk : st2.opkEntries.map Prod.fst = st1.opkEntries.map Prod.fst) :
    opkSlotAtOrd S st2 opkOrd = opkSlotAtOrd S st1 opkOrd := by
  rw [opkSlotAtOrd_eq, opkSlotAtOrd_eq]
  exact (ordLookup_map_proj (opkSlotFlatIdx S) Prod.fst _ _ _).symm.trans
    (hOpk ▸ ordLookup_map_proj (opkSlotFlatIdx S) Prod.fst _ _ _)

private theorem opkSessions_map_sid_of_map_sid {S : Setup} {st1 st2 : KeyIndState S}
    (hSess : st2.sessions.map KeyIndInitiatorEntry.sid = st1.sessions.map KeyIndInitiatorEntry.sid) :
    (opkSessions st2).map KeyIndInitiatorEntry.sid = (opkSessions st1).map KeyIndInitiatorEntry.sid := by
  have hf : ∀ L : List (KeyIndInitiatorEntry S),
      (L.filter isOpkInitSession).map KeyIndInitiatorEntry.sid =
        (L.map KeyIndInitiatorEntry.sid).filter (fun sid => match sid with | .sendOPK _ _ => true | _ => false) :=
                                                                                                    by
    intro L
    induction L with
    | nil => rfl
    | cons s ss ih =>
      rw [List.filter_cons, List.map_cons, List.filter_cons]
      change (if match s.sid with | .sendOPK _ _ => true | _ => false then s :: _ else _).map _ = _
      cases h : s.sid <;> simp [h, ih]
  unfold opkSessions
  rw [hf, hf, hSess]

private theorem sessOpkSlotAtOrd_eq_of_map_sid {S : Setup} {st1 st2 : KeyIndState S} (sOpkOrd : Nat)
    (hSess : st2.sessions.map KeyIndInitiatorEntry.sid = st1.sessions.map KeyIndInitiatorEntry.sid) :
    sessOpkSlotAtOrd S st2 sOpkOrd = sessOpkSlotAtOrd S st1 sOpkOrd := by
  rw [sessOpkSlotAtOrd_eq, sessOpkSlotAtOrd_eq]
  exact (ordLookup_map_proj initSessionSlotIdx KeyIndInitiatorEntry.sid _ _ _).symm.trans
    (opkSessions_map_sid_of_map_sid hSess ▸ ordLookup_map_proj initSessionSlotIdx KeyIndInitiatorEntry.sid _ _ _)

private theorem opkSessions_length_eq_of_map_sid {S : Setup} {st1 st2 : KeyIndState S}
    (hSess : st2.sessions.map KeyIndInitiatorEntry.sid = st1.sessions.map KeyIndInitiatorEntry.sid) :
    (opkSessions st2).length = (opkSessions st1).length := by
  simpa using congrArg List.length (opkSessions_map_sid_of_map_sid hSess)

private def SlotRetargetOpk {S : Setup} (o1 o2 : ℕ) (st : KeyIndState S) : Prop :=
  o1 = o2 ∨ ((∀ kv ∈ st.opkEntries, (opkSlotFlatIdx S kv.1 == o1) = false) ∧
    (∀ kv ∈ st.opkEntries, (opkSlotFlatIdx S kv.1 == o2) = false))

private def SlotRetargetSess {S : Setup} (s1 s2 : ℕ) (st : KeyIndState S) : Prop :=
  s1 = s2 ∨ ((∀ s ∈ st.sessions, (initSessionSlotIdx s.sid == s1) = false) ∧
    (∀ s ∈ st.sessions, (initSessionSlotIdx s.sid == s2) = false))

private theorem deadDh4_retarget {S : Setup} (P : Primitives) (s1 s2 o1 o2 : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S) (hS : SlotRetargetSess s1 s2 hst.base)
    (hO : SlotRetargetOpk o1 o2 hst.base) :
    deadDh4 P s1 o1 V hst = deadDh4 P s2 o2 V hst := by
  have hOeq : opkTargetIsV o1 V hst = opkTargetIsV o2 V hst :=
    hO.elim (fun h => h ▸ rfl) fun ⟨h1, h2⟩ => by
      unfold opkTargetIsV
      rw [List.all_eq_true.mpr fun kv hm => by simp [h1 kv hm],
          List.all_eq_true.mpr fun kv hm => by simp [h2 kv hm]]
  have hSeq : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == s1) =
      hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == s2) :=
    hS.elim (fun h => h ▸ rfl) fun ⟨h1, h2⟩ => by
      rw [List.find?_eq_none.mpr fun s hs => by simp [h1 s hs],
          List.find?_eq_none.mpr fun s hs => by simp [h2 s hs]]
  unfold deadDh4
  rw [hOeq, hSeq]

private theorem fgSimInvDh4_1Key_retarget {S : Setup} {b : QueryBudget} {P : Primitives}
    {hP : CryptoWellFormedPrimitivesδ P} {s1 s2 o1 o2 : ℕ} {uSk vSk : Bytes}
    {huSk : uSk.length = 32} {hvSk : vSk.length = 32} {rem : ℕ}
    {hst : KeyIndFgCutoffState S} {st : FgKeyInd1KeySimState S}
    (hInv : FgSimInvDh4_1Key S b P hP s1 o1 uSk vSk huSk hvSk rem hst st)
    (hS : SlotRetargetSess s1 s2 hst.base) (hO : SlotRetargetOpk o1 o2 hst.base) :
    FgSimInvDh4_1Key S b P hP s2 o2 uSk vSk huSk hvSk rem hst st := by
  rcases hInv with ⟨hBase, hAdv, hCache, hFgLen, hAdvLen, hVEc, hOV1, hPrin, hSpk, hOpk1, hSess1⟩
  have hOeq : eraseOpkEntriesFg S o1 hst.base.opkEntries = eraseOpkEntriesFg S o2 hst.base.opkEntries :=
    hO.elim (fun h => h ▸ rfl) fun ⟨h1, h2⟩ =>
      List.map_congr_left fun ⟨k, e⟩ hm => by dsimp only [eraseOpkEntryFg]; simp [h1 (k, e) hm, h2 (k, e) hm]
  have hSeq : eraseSessionsFg s1 hst.base.sessions = eraseSessionsFg s2 hst.base.sessions :=
    hS.elim (fun h => h ▸ rfl) fun ⟨h1, h2⟩ =>
      List.map_congr_left fun s hm => by unfold eraseSessionEntryFg; rw [h1 s hm, h2 s hm]
  refine ⟨by rw [hBase]; unfold eraseStateFgOpk; rw [hOeq, hSeq],
    hAdv, hCache, hFgLen, hAdvLen, hVEc,
    hO.elim (fun h => h ▸ hOV1) fun ⟨_, h2⟩ => List.all_eq_true.mpr fun kv hm => by simp [h2 kv hm],
    hPrin, hSpk,
    fun kv hMem => ⟨(hOpk1 kv hMem).1, (hOpk1 kv hMem).2.1, fun hEq2 =>
      hO.elim (fun h => (hOpk1 kv hMem).2.2 (h ▸ hEq2)) fun ⟨_, h2⟩ => absurd (h2 kv hMem) (by simp [hEq2])⟩,
    fun s hMem => ⟨(hSess1 s hMem).1, (hSess1 s hMem).2.1, fun hEq2 =>
      hS.elim (fun h => (hSess1 s hMem).2.2 (h ▸ hEq2)) fun ⟨_, h2⟩ => absurd (h2 s hMem) (by simp [hEq2])⟩⟩

private def stepOpkSlot {S : Setup} (opkOrd : Nat) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) : Nat :=
  if opkOrd < hst.base.opkEntries.length then opkSlotAtOrd S hst.base opkOrd
  else match q with
    | .genOPK u j o => if !hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) &&
        (hst.base.opkEntries.length == opkOrd) then opkFlatIdx S u j o else S.N_opk_tot
    | _ => S.N_opk_tot

private def stepSessOpkSlot {S : Setup} (sOpkOrd : Nat) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) : Nat :=
  if sOpkOrd < (opkSessions hst.base).length then sessOpkSlotAtOrd S hst.base sOpkOrd
  else match q with
    | .initiateOPK u i bundle => if bundle.opkB?.isSome && !hst.base.sessions.any (fun e =>
        e.sid == .sendOPK u i) &&
        ((opkSessions hst.base).length == sOpkOrd) then initSessionSlotIdx (.sendOPK u i) else S.N_send_tot
    | _ => S.N_send_tot

private theorem opk_absent_N {S : Setup} {st : KeyIndState S} (hV : MiniValid S st) :
    ∀ kv ∈ st.opkEntries, (opkSlotFlatIdx S kv.1 == S.N_opk_tot) = false := fun kv hm =>
  have hb := hV.1 kv hm
  beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (opkSlotFlatIdx_lt S hb.1 hb.2.1 hb.2.2))

private theorem sess_absent_N {S : Setup} {st : KeyIndState S} (hV : MiniValid S st) :
    ∀ s ∈ st.sessions, (initSessionSlotIdx s.sid == S.N_send_tot) = false := fun s hm =>
  beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId s.sid (hV.2 s hm)))

private theorem opk_absent_of_fresh {S : Setup} {st : KeyIndState S} (hV : MiniValid S st)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hAny : st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false) :
    ∀ kv ∈ st.opkEntries, (opkSlotFlatIdx S kv.1 == opkFlatIdx S u j o) = false := fun kv hm =>
  Bool.eq_false_iff.mpr fun hEq => by
    have hb := hV.1 kv hm
    exact Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
      ⟨kv, hm, beq_iff_eq.mpr (opkSlotFlatIdx_inj S hb.2.1 hb.2.2 j.isLt o.isLt (beq_iff_eq.mp hEq))⟩))

private theorem sess_absent_of_fresh {S : Setup} {st : KeyIndState S} (sid : SessionId S)
    (hSend : IsSendSessionId S sid) (hAny : st.sessions.any (fun e => e.sid == sid) = false) :
    ∀ s ∈ st.sessions, (initSessionSlotIdx s.sid == initSessionSlotIdx sid) = false := fun s hm =>
  Bool.eq_false_iff.mpr fun hEq => Bool.false_ne_true (hAny.symm.trans (List.any_eq_true.mpr
    ⟨s, hm, beq_iff_eq.mpr (initSessionSlotIdx_inj_of_lt (beq_iff_eq.mp hEq)
        (initSessionSlotIdx_lt_of_isSendSessionId sid hSend))⟩))

private theorem stepOpkSlot_retarget_pre {S : Setup} (opkOrd : ℕ) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : MiniValid S hst.base) :
    SlotRetargetOpk (opkSlotAtOrd S hst.base opkOrd) (stepOpkSlot opkOrd q hst) hst.base := by
  by_cases hLt : opkOrd < hst.base.opkEntries.length
  · exact Or.inl (by simp [stepOpkSlot, hLt])
  · refine Or.inr ⟨by rw [opkSlotAtOrd_eq, ordLookup_of_ge (Nat.le_of_not_lt hLt)]; exact opk_absent_N hV, ?_⟩
    unfold stepOpkSlot
    simp only [hLt, ↓reduceIte]
    cases q with
    | genOPK u j o =>
      dsimp only
      split_ifs with hC
      · exact opk_absent_of_fresh hV u j o (by simpa using (Bool.and_eq_true_iff.mp hC).1)
      · exact opk_absent_N hV
    | _ => exact opk_absent_N hV

private theorem stepSessOpkSlot_retarget_pre {S : Setup} (sOpkOrd : ℕ) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : MiniValid S hst.base) :
    SlotRetargetSess (sessOpkSlotAtOrd S hst.base sOpkOrd) (stepSessOpkSlot sOpkOrd q hst) hst.base := by
  by_cases hLt : sOpkOrd < (opkSessions hst.base).length
  · exact Or.inl (by simp [stepSessOpkSlot, hLt])
  · refine Or.inr ⟨by rw [sessOpkSlotAtOrd_eq, ordLookup_of_ge (Nat.le_of_not_lt hLt)]; exact sess_absent_N hV, ?_⟩
    unfold stepSessOpkSlot
    simp only [hLt, ↓reduceIte]
    cases q with
    | initiateOPK u i bundle =>
      dsimp only
      split_ifs with hC
      · exact sess_absent_of_fresh (.sendOPK u i) trivial
          (by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hC).1).2)
      · exact sess_absent_N hV
    | _ => exact sess_absent_N hV

private theorem genOPK_beq_stepOpkSlot {S : Setup} (opkOrd : ℕ)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hst : KeyIndFgCutoffState S) (hV : MiniValid S hst.base)
    (hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false) :
    (opkFlatIdx S u j o == stepOpkSlot opkOrd (.genOPK u j o) hst) = (hst.base.opkEntries.length == opkOrd) := by
  unfold stepOpkSlot
  by_cases hLt : opkOrd < hst.base.opkEntries.length
  · simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
    rcases ordLookup_mem_of_lt (proj := fun kv : (Nat × Nat × Nat) × OpkEntry =>
        opkSlotFlatIdx S kv.1) (dflt := S.N_opk_tot) hLt with ⟨kv, hm, hk⟩
    rw [opkSlotAtOrd_eq, hk, BEq.comm]
    exact opk_absent_of_fresh hV u j o hAny kv hm
  · simp only [hLt, ↓reduceIte, hAny, Bool.not_false, Bool.true_and]
    cases (hst.base.opkEntries.length == opkOrd) <;> simp [opkFlatIdx,
        Nat.ne_of_lt (opkSlotFlatIdx_lt S u.isLt j.isLt o.isLt)]

private theorem initiateOPK_beq_stepSessOpkSlot {S : Setup} (sOpkOrd : ℕ)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (bundle : PreKeyBundleInput)
    (hst : KeyIndFgCutoffState S) (hOpk : bundle.opkB?.isSome = true)
    (hAny : hst.base.sessions.any (fun e => e.sid == .sendOPK u i) = false) :
    (initSessionSlotIdx (.sendOPK u i) == stepSessOpkSlot sOpkOrd (.initiateOPK u i bundle) hst) =
      ((opkSessions hst.base).length == sOpkOrd) := by
  unfold stepSessOpkSlot
  by_cases hLt : sOpkOrd < (opkSessions hst.base).length
  · simp only [hLt, ↓reduceIte, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hLt)]
    rcases ordLookup_mem_of_lt (proj := fun s : KeyIndInitiatorEntry S =>
        initSessionSlotIdx s.sid) (dflt := S.N_send_tot) hLt with ⟨se, hm, hs⟩
    rw [sessOpkSlotAtOrd_eq, hs, BEq.comm]
    exact sess_absent_of_fresh (.sendOPK u i) trivial hAny se (List.mem_of_mem_filter hm)
  · simp only [hLt, ↓reduceIte, hOpk, hAny, Bool.not_false, Bool.true_and]
    cases ((opkSessions hst.base).length == sOpkOrd) <;>
      simp [Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial)]

private theorem sendNoOPK_beq_stepSessOpkSlot {S : Setup} (sOpkOrd : ℕ)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (bundle : PreKeyBundleInput) (hst : KeyIndFgCutoffState S) :
    (initSessionSlotIdx (.sendNoOPK u i) == stepSessOpkSlot sOpkOrd (.initiateNoOPK u i bundle) hst) = false := by
  unfold stepSessOpkSlot
  by_cases hLt : sOpkOrd < (opkSessions hst.base).length
  · simp only [hLt, ↓reduceIte]
    rcases ordLookup_mem_of_lt (proj := fun s : KeyIndInitiatorEntry S =>
        initSessionSlotIdx s.sid) (dflt := S.N_send_tot) hLt with ⟨se, hm, hs⟩
    rw [sessOpkSlotAtOrd_eq, hs]
    have hIsOpk := (List.mem_filter.mp hm).2
    cases hSid : se.sid with
    | sendOPK u' i' =>
      exact Bool.eq_false_iff.mpr fun hEq => by
        cases initSessionSlotIdx_inj_of_lt (beq_iff_eq.mp hEq) (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK
            u' i') trivial)
    | _ => simp [isOpkInitSession, hSid] at hIsOpk
  · simp only [hLt, ↓reduceIte]
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i))

private theorem pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq {S : Setup} (sOpkOrd opkOrd : ℕ)
    (uSk vSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (hV : MiniValid S
        hst.base) :
    (pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P q).run hst =
      (pqxdhKeyIndFgPreImpl1KeyOpk (stepSessOpkSlot sOpkOrd q hst) (stepOpkSlot opkOrd q hst)
        (some uSk) (some vSk) S P q).run hst := by
  dsimp only [pqxdhKeyIndFgPreImpl1KeyOrdOpk, StateT_run_mk]
  cases q with
  | genOPK u j o =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk liftFgBase
        fgPreGenOPK
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · have h1 : (opkFlatIdx S u j o == curOpkSlot opkOrd (.genOPK u j o) hst) =
        (hst.base.opkEntries.length == opkOrd) := by
        unfold curOpkSlot; cases (hst.base.opkEntries.length == opkOrd) <;> simp [opkFlatIdx,
            Nat.ne_of_lt (opkSlotFlatIdx_lt S u.isLt j.isLt o.isLt)]
      simp only [Bool.false_eq_true, ↓reduceIte, h1, genOPK_beq_stepOpkSlot opkOrd u j o hst hV hAny]
    · simp
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk
        pqxdhKeyIndFgPreImpl liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hOpt : bundle.opkB? with
    | none => simp
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      unfold fgPreInitiate
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases hAny : hst.base.sessions.any (fun e => e.sid == .sendOPK u i)
      · have h1 : (initSessionSlotIdx (.sendOPK u i) == curSessOpkSlot sOpkOrd (.initiateOPK u i bundle) hst) =
            ((opkSessions hst.base).length == sOpkOrd) := by
          unfold curSessOpkSlot; cases ((opkSessions hst.base).length == sOpkOrd) <;>
            simp [Nat.ne_of_lt (initSessionSlotIdx_lt_of_isSendSessionId (.sendOPK u i) trivial)]
        simp only [Bool.false_eq_true, ↓reduceIte, h1,
          initiateOPK_beq_stepSessOpkSlot sOpkOrd u i bundle hst (by simp [hOpt]) hAny]
      · simp
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk
        pqxdhKeyIndFgPreImpl liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB? with
    | some _ => simp
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      unfold fgPreInitiate
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      have h1 : (initSessionSlotIdx (.sendNoOPK u i) == curSessOpkSlot sOpkOrd (.initiateNoOPK u i bundle) hst) =
          false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (initSessionSlotIdx_sendNoOPK_lt u i))
      simp only [h1, sendNoOPK_beq_stepSessOpkSlot sOpkOrd u i bundle hst]
  | _ => rfl

/-! ## Post-step retargeting and active step coupling -/

private def isInitiateOpkQuery {S : Setup} : KeyIndQuery S → Bool
  | .initiateOPK _ _ _ => true
  | _ => false

private theorem stepOpkSlot_eq_of_ne_genOPK {S : Setup} (opkOrd : Nat) (q : KeyIndQuery S)
    (hq : ∀ u j o, q ≠ .genOPK u j o) (hst : KeyIndFgCutoffState S) :
    stepOpkSlot opkOrd q hst = opkSlotAtOrd S hst.base opkOrd := by
  unfold stepOpkSlot
  split_ifs with hLt
  · rfl
  · rw [opkSlotAtOrd_eq, ordLookup_of_ge (Nat.le_of_not_lt hLt)]
    cases q with | genOPK u j o => exact absurd rfl (hq u j o) | _ => rfl

private theorem stepSessOpkSlot_eq_of_ne_initiateOPK {S : Setup} (sOpkOrd : Nat) (q : KeyIndQuery S)
    (hq : ∀ u i b, q ≠ .initiateOPK u i b) (hst : KeyIndFgCutoffState S) :
    stepSessOpkSlot sOpkOrd q hst = sessOpkSlotAtOrd S hst.base sOpkOrd := by
  unfold stepSessOpkSlot
  split_ifs with hLt
  · rfl
  · rw [sessOpkSlotAtOrd_eq, ordLookup_of_ge (Nat.le_of_not_lt hLt)]
    cases q with | initiateOPK u i b => exact absurd rfl (hq u i b) | _ => rfl

private theorem pqxdhKeyIndFgPreImpl1KeyOrdOpk_step_props {S : Setup} (sOpkOrd opkOrd : ℕ)
    (uSk vSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hV : MiniValid S hst.base) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P q).run hst)) :
    MiniValid S x.2.base ∧ x.2.base.spkBundles.length ≤ hst.base.spkBundles.length + 1 ∧
    SlotRetargetOpk (stepOpkSlot opkOrd q hst) (opkSlotAtOrd S x.2.base opkOrd) x.2.base ∧
    SlotRetargetSess (stepSessOpkSlot sOpkOrd q hst) (sessOpkSlotAtOrd S x.2.base sOpkOrd) x.2.base ∧
    (opkSessions x.2.base).length =
      (if isInitiateOpkQuery q && (x.2.base.sessions.length != hst.base.sessions.length)
       then (opkSessions hst.base).length + 1 else (opkSessions hst.base).length) := by
  rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq sOpkOrd opkOrd uSk vSk P q hst hV] at hx
  have hUnch (hSpk : x.2.base.spkBundles.length ≤ hst.base.spkBundles.length + 1)
      (hOpkMap : x.2.base.opkEntries.map Prod.fst = hst.base.opkEntries.map Prod.fst)
      (hSessMap : x.2.base.sessions.map KeyIndInitiatorEntry.sid = hst.base.sessions.map KeyIndInitiatorEntry.sid)
      (hNoGenOpk : ∀ u j o, q ≠ .genOPK u j o) (hNoInitOpk : ∀ u i b, q ≠ .initiateOPK u i b) :
      MiniValid S x.2.base ∧ x.2.base.spkBundles.length ≤ hst.base.spkBundles.length + 1 ∧
      SlotRetargetOpk (stepOpkSlot opkOrd q hst) (opkSlotAtOrd S x.2.base opkOrd) x.2.base ∧
      SlotRetargetSess (stepSessOpkSlot sOpkOrd q hst) (sessOpkSlotAtOrd S x.2.base sOpkOrd) x.2.base ∧
      (opkSessions x.2.base).length =
        (if isInitiateOpkQuery q && (x.2.base.sessions.length != hst.base.sessions.length)
         then (opkSessions hst.base).length + 1 else (opkSessions hst.base).length) := by
    have hSessLen : x.2.base.sessions.length = hst.base.sessions.length :=
        by simpa using congrArg List.length hSessMap
    exact ⟨miniValid_of_maps hV hOpkMap hSessMap, hSpk,
      Or.inl (by rw [stepOpkSlot_eq_of_ne_genOPK opkOrd q hNoGenOpk hst, opkSlotAtOrd_eq_of_map_fst opkOrd hOpkMap]),
      Or.inl (by rw [stepSessOpkSlot_eq_of_ne_initiateOPK sOpkOrd q hNoInitOpk hst,
                 sessOpkSlotAtOrd_eq_of_map_sid sOpkOrd hSessMap]),
      by rw [opkSessions_length_eq_of_map_sid hSessMap, hSessLen]; simp⟩
  cases q with
  | initPrin u =>
    dsimp only [pqxdhKeyIndFgPreImpl1KeyOpk] at hx
    rcases fgPreInitPrin1Key_elim false S.N_id none P u hst x hx with hB | ⟨_, _, _, hB⟩ <;>
      exact hUnch (by simp [hB]) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | genSPK u j =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk
        pqxdhKeyIndFgPreImpl fgPreGenSPK at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
        intro h
        have hB := (Prod.mk.inj h).2
        exact hUnch (by rw [hB]; omega) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
              Set.mem_singleton_iff]
        rintro ⟨_, _, _, _, _, _, _, _, h⟩
        have hB := (Prod.mk.inj h).2
        exact hUnch (by rw [hB]; simp) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro h
      have hB := (Prod.mk.inj h).2
      exact hUnch (by rw [hB]; omega) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | genOPK u j o =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk fgPreGenOPK
        at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
      rintro ⟨_, _, h⟩
      have hB := (Prod.mk.inj h).2
      refine ⟨⟨fun kv hm =>
          by rw [hB] at hm; exact (List.mem_cons.mp hm).elim (fun h => h ▸ ⟨u.isLt, j.isLt, o.isLt⟩) (hV.1 kv),
        by rw [hB]; exact hV.2⟩, by rw [hB]; dsimp; omega, Or.inl ?_,
        Or.inl (by rw [stepSessOpkSlot_eq_of_ne_initiateOPK sOpkOrd _ (fun _ _ _ h => by cases h) hst,
          sessOpkSlotAtOrd_eq_of_map_sid (st1 := hst.base) (st2 := x.2.base) sOpkOrd (by rw [hB])]),
        by rw [opkSessions_length_eq_of_map_sid (st1 := hst.base) (st2 := x.2.base) (by rw [hB])]; simp [isInitiateOpkQuery]⟩
      unfold stepOpkSlot
      by_cases hLt : opkOrd < hst.base.opkEntries.length
      · simp only [hLt, ↓reduceIte, opkSlotAtOrd_eq, hB, ordLookup_cons_of_lt _ _ _ hLt]
      · simp only [hLt, ↓reduceIte, hAny, Bool.not_false, Bool.true_and]
        by_cases hEqOrd : hst.base.opkEntries.length = opkOrd
        · subst hEqOrd
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [opkSlotAtOrd_eq, hB]
          dsimp only
          rw [ordLookup_cons_eq]
          rfl
        · simp only [beq_eq_false_iff_ne.mpr hEqOrd, Bool.false_eq_true, ↓reduceIte]
          rw [opkSlotAtOrd_eq, hB]
          exact (ordLookup_of_ge (by dsimp; omega)).symm
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro h
      have hB := (Prod.mk.inj h).2
      refine ⟨by rw [hB]; exact hV, by rw [hB]; omega, Or.inl ?_,
        Or.inl (by rw [stepSessOpkSlot_eq_of_ne_initiateOPK sOpkOrd _ (fun _ _ _ h => by cases h) hst, hB]),
        by rw [hB]; simp [isInitiateOpkQuery]⟩
      unfold stepOpkSlot
      by_cases hLt : opkOrd < hst.base.opkEntries.length
      · simp only [hLt, ↓reduceIte, hB]
      · simp only [hLt, ↓reduceIte, hAny, Bool.not_true, Bool.false_and, Bool.false_eq_true]
        rw [hB, opkSlotAtOrd_eq, ordLookup_of_ge (Nat.le_of_not_lt hLt)]
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk
        pqxdhKeyIndFgPreImpl at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    cases hOpt : bundle.opkB? with
    | none =>
      simp only [hOpt, Option.isNone_none, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
      have hB := (Prod.mk.inj hb).2
      refine ⟨by rw [hB]; exact hV, by rw [hB]; omega,
        Or.inl (by rw [stepOpkSlot_eq_of_ne_genOPK opkOrd _ (fun _ _ _ h => by cases h) hst, hB]), Or.inl ?_, by rw [hB]; simp [isInitiateOpkQuery]⟩
      unfold stepSessOpkSlot
      by_cases hLt : sOpkOrd < (opkSessions hst.base).length
      · simp only [hLt, ↓reduceIte, hB]
      · simp only [hLt, ↓reduceIte, hOpt, Option.isSome_none, Bool.false_and, Bool.false_eq_true]
        rw [hB, sessOpkSlotAtOrd_eq, ordLookup_of_ge (Nat.le_of_not_lt hLt)]
    | some _ =>
      simp only [hOpt, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hb
      rcases fgPreInitiate_elim_sid false _ (some uSk) P (.sendOPK u i) u bundle hst.base (x.1, x.2.base) hb with
        hB | ⟨se, _, hSid, hAnyF, hB⟩
      · dsimp only at hB
        have hPre := stepSessOpkSlot_retarget_pre sOpkOrd (.initiateOPK u i bundle) hst hV
        refine ⟨by rw [hB]; exact hV, by rw [hB]; omega,
          Or.inl (by rw [stepOpkSlot_eq_of_ne_genOPK opkOrd _ (fun _ _ _ h => by cases h) hst, hB]),
          by unfold SlotRetargetSess at hPre ⊢; rw [hB]; exact hPre.elim (fun h => Or.inl h.symm) fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩,
          by rw [hB]; simp [isInitiateOpkQuery]⟩
      · dsimp only at hB
        have hIsOpk : isOpkInitSession se = true := by
          unfold isOpkInitSession
          rw [hSid]
        have hOpkCons : opkSessions x.2.base = se :: opkSessions hst.base := by
          unfold opkSessions
          rw [hB, List.filter_cons, hIsOpk]
          simp
        refine ⟨⟨by rw [hB]; exact hV.1, fun s hs => by rw [hB] at hs; exact (List.mem_cons.mp hs).elim (fun h => h ▸ hSid ▸ trivial) (hV.2 s)⟩,
          by rw [hB]; dsimp only; omega, Or.inl (by rw [stepOpkSlot_eq_of_ne_genOPK opkOrd _ (fun _ _ _ h => by cases h) hst,
            opkSlotAtOrd_eq_of_map_fst (st1 := hst.base) (st2 := x.2.base) opkOrd (by rw [hB])]),
          Or.inl ?_, by rw [hOpkCons, hB]; simp [isInitiateOpkQuery]⟩
        unfold stepSessOpkSlot
        by_cases hLt : sOpkOrd < (opkSessions hst.base).length
        · simp only [hLt, ↓reduceIte, sessOpkSlotAtOrd_eq, hOpkCons, ordLookup_cons_of_lt _ _ _ hLt]
        · simp only [hLt, ↓reduceIte, hOpt, Option.isSome_some, hAnyF, Bool.not_false, Bool.true_and]
          by_cases hEqOrd : (opkSessions hst.base).length = sOpkOrd
          · subst hEqOrd
            simp only [beq_self_eq_true, ↓reduceIte, sessOpkSlotAtOrd_eq, hOpkCons, ordLookup_cons_eq, hSid]
          · simp only [beq_eq_false_iff_ne.mpr hEqOrd, Bool.false_eq_true, ↓reduceIte]
            rw [sessOpkSlotAtOrd_eq, hOpkCons, ordLookup_of_ge (by dsimp; omega)]
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndFgPreImpl1KeyOpk Proofs.SignalPqxdh.Security.FgGapDh.Opk.pqxdhKeyIndFgPreImplOpk
        pqxdhKeyIndFgPreImpl at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    cases hOpt : bundle.opkB? with
    | some _ =>
      simp only [hOpt, Option.isSome_some, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
      have hB := (Prod.mk.inj hb).2
      exact hUnch (by rw [hB]; omega) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    | none =>
      simp only [hOpt, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hb
      rcases fgPreInitiate_elim_sid false _ (some uSk) P (.sendNoOPK u i) u bundle hst.base (x.1, x.2.base) hb with
        hB | ⟨se, _, hSid, _, hB⟩
      · dsimp only at hB
        exact hUnch (by rw [hB]; omega) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
      · dsimp only at hB
        have hOpkSessEq : opkSessions x.2.base = opkSessions hst.base := by
          unfold opkSessions
          rw [hB, List.filter_cons]
          simp [isOpkInitSession, hSid]
        exact ⟨⟨by rw [hB]; exact hV.1, fun s hs => by rw [hB] at hs; exact (List.mem_cons.mp hs).elim (fun h => h ▸ hSid ▸ trivial) (hV.2 s)⟩,
          by rw [hB]; dsimp only; omega,
          Or.inl (by rw [stepOpkSlot_eq_of_ne_genOPK opkOrd _ (fun _ _ _ h => by cases h) hst,
            opkSlotAtOrd_eq_of_map_fst (st1 := hst.base) (st2 := x.2.base) opkOrd (by rw [hB])]),
          Or.inl (by rw [stepSessOpkSlot_eq_of_ne_initiateOPK sOpkOrd _ (fun _ _ _ h => by cases h) hst,
                     sessOpkSlotAtOrd_eq, sessOpkSlotAtOrd_eq, hOpkSessEq]),
          by rw [hOpkSessEq]; simp [isInitiateOpkQuery]⟩
  | corruptIK _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.PqxdhStepShape] at hShape
    rcases hShape with hB | hB <;> exact hUnch
        (by simp [hB]) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | revealSpkSk _ _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    dsimp only [Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.PqxdhStepShape] at hShape
    rcases hShape with hB | hB <;> exact hUnch
        (by simp [hB]) (by rw [hB]) (by rw [hB]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | acceptOPK _ _ _ _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    rcases hShape with ⟨_, hSpk, hSess, hOpkMap⟩
    exact hUnch (by rw [hSpk]; omega) (by simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hOpkMap)
      (by rw [hSess]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | testSession _ | revealSessionKey _ =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    rcases hShape with ⟨_, hSpk, hOpk, hSessMap⟩
    exact hUnch (by rw [hSpk]; omega) (by rw [hOpk])
      (by simpa only [List.map_map, Function.comp_def] using congrArg (List.map Prod.fst) hSessMap)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | acceptNoOPK _ _ _ _ | roQuery _ | registerKey _ | revealDhSecrets =>
    have hShape := Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveLengths.mem_support_pqxdhKeyIndImpl
      true S P _ hst.base (x.1, x.2.base) (mem_support_pqxdhKeyIndFgImpl_base P _ hst x hx)
    rcases hShape with ⟨_, hSpk, hOpk, hSess⟩
    exact hUnch (by rw [hSpk]; omega) (by rw [hOpk]) (by rw [hSess]) (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)

private theorem pqxdhKeyIndFgPreImpl1KeyOrdOpk_preserves_deadDh4Ord {S : Setup}
    (sOpkOrd opkOrd : ℕ) (uSk vSk : Bytes) (P : Primitives) (q : KeyIndQuery S)
    (hst : KeyIndFgCutoffState S) (hV : MiniValid S hst.base)
    (hDead : deadDh4 P (sessOpkSlotAtOrd S hst.base sOpkOrd) (opkSlotAtOrd S hst.base opkOrd) (P.x25519Base vSk)
        hst = true)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P q).run hst)) :
    deadDh4 P (sessOpkSlotAtOrd S x.2.base sOpkOrd) (opkSlotAtOrd S x.2.base opkOrd) (P.x25519Base vSk) x.2 = true :=
        by
  have hsLt : sessOpkSlotAtOrd S hst.base sOpkOrd < S.N_send_tot := by
    have hD := hDead
    unfold deadDh4 at hD
    cases hF : hst.base.sessions.find? (fun s =>
        initSessionSlotIdx s.sid == sessOpkSlotAtOrd S hst.base sOpkOrd) with
    | none =>
        rw [hF] at hD
        simp at hD
    | some se =>
      have hEq : initSessionSlotIdx se.sid = sessOpkSlotAtOrd S hst.base sOpkOrd :=
        beq_iff_eq.mp (List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid ==
            sessOpkSlotAtOrd S hst.base sOpkOrd) hF)
      exact hEq ▸ initSessionSlotIdx_lt_of_isSendSessionId se.sid (hV.2 se (List.mem_of_find?_eq_some hF))
  have hStepSessEq : stepSessOpkSlot sOpkOrd q hst = sessOpkSlotAtOrd S hst.base sOpkOrd := by
    simp [stepSessOpkSlot,
        Nat.lt_of_not_ge fun hGe => Nat.lt_irrefl _ (by rwa [sessOpkSlotAtOrd_eq, ordLookup_of_ge hGe] at hsLt)]
  have hDeadPre : deadDh4 P (stepSessOpkSlot sOpkOrd q hst) (stepOpkSlot opkOrd q hst) (P.x25519Base vSk) hst =
      true :=
    (deadDh4_retarget P _ _ _ _ _ hst (stepSessOpkSlot_retarget_pre sOpkOrd q hst hV) (stepOpkSlot_retarget_pre
        opkOrd q hst hV)).symm.trans hDead
  rcases pqxdhKeyIndFgPreImpl1KeyOrdOpk_step_props sOpkOrd opkOrd uSk vSk P q hst hV x hx with ⟨_, _, hRetOpk,
      hRetSess, _⟩
  rw [pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq sOpkOrd opkOrd uSk vSk P q hst hV] at hx
  exact (deadDh4_retarget P _ _ _ _ _ x.2 hRetSess hRetOpk).symm.trans
    (pqxdhKeyIndFgPreImpl1KeyOpk_preserves_deadDh4 P _ _ (hStepSessEq ▸ hsLt) uSk vSk q hst hDeadPre x hx)

private def nextActiveStateDh4 {S : Setup} (q : KeyIndQuery S)
    (stA : FgKeyInd1KeyActiveSimState S) (st1' : FgKeyInd1KeySimState S) : FgKeyInd1KeyActiveSimState S :=
  if isInitiateOpkQuery q then
    let cnt' := if st1'.sim.base.sessions.length != stA.st1.sim.base.sessions.length then stA.sendOpkCnt +
        1 else stA.sendOpkCnt
    { stA with st1 := st1', sendOpkCnt := cnt' }
  else { stA with st1 := st1' }

private def FgActiveRelDh4 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOpkOrd opkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) : Prop :=
  FgSimInvDh4_1Key S b P hP (sessOpkSlotAtOrd S hst.base sOpkOrd) (opkSlotAtOrd S hst.base opkOrd) uSk vSk huSk
      hvSk rem hst stA.st1 ∧
  stA.resolvedPrin? = none ∧ stA.sendOpkCnt = (opkSessions hst.base).length ∧ hst.base.spkBundles.length + rem ≤
      b.q_total

private theorem fgKeyInd1KeyActiveStepPure_dh4_eq {S : Setup} (b : QueryBudget)
    (sOpkOrd opkOrd : Nat) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : Nat) (hst : KeyIndFgCutoffState S)
    (stA : FgKeyInd1KeyActiveSimState S) (hV : MiniValid S hst.base)
    (hRel : FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk huSk hvSk (rem + 1) hst stA) :
    let sIdx := stepSessOpkSlot sOpkOrd q hst
    let oIdx := stepOpkSlot opkOrd q hst
    let U := P.x25519Base uSk
    let V := P.x25519Base vSk
    fgKeyInd1KeyActiveStepPure (activeParamsDh4 b U V sOpkOrd opkOrd) P uSk P.isValidDhTriple S b.q_total q stA =
      ((fgKeyInd1KeySimImplOpk P uSk P.isValidDhTriple sIdx oIdx S b.q_total U V q).run stA.st1 >>=
        fun p => pure (p.1, nextActiveStateDh4 q stA p.2)) := by
  intro sIdx oIdx U V
  rcases hRel with ⟨hInv0, hResNone, hCntEq, hSpkRem⟩
  have hBase : stA.st1.sim.base = eraseStateFgOpk sIdx oIdx hst.base :=
    (fgSimInvDh4_1Key_retarget hInv0 (stepSessOpkSlot_retarget_pre sOpkOrd q hst hV) (stepOpkSlot_retarget_pre
        opkOrd q hst hV)).1
  cases q with
  | initPrin u =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh4 fgInitPrin1KeyActivePure
      fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk fgInitPrin1KeyPure nextActiveStateDh4 isInitiateOpkQuery
    dsimp only [StateT_run_mk]; cases stA.st1.sim.base.principals.any (fun (idx, _) => idx == u.val) <;> simp
  | genSPK u j =>
    have hSpkNe : (stA.st1.sim.base.spkBundles.length == b.q_total + 1) = false :=
      beq_eq_false_iff_ne.mpr (by rw [hBase]; dsimp only [eraseStateFgOpk]; omega)
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh4 fgGenSPK1KeyActivePure fgGenSpkActivePure
      fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk fgGenSPK1KeyPure fgKeyIndStepPure nextActiveStateDh4
          isInitiateOpkQuery
    simp only [StateT_run_mk, hResNone, optNatMatches_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases stA.st1.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases stA.st1.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp
      | some p =>
        rcases p with ⟨_, _⟩
        simp [hSpkNe, spkBundleFlatIdx_ne_noSpkIdx S u j]
    · simp
  | genOPK u j o =>
    have hOpkLen : stA.st1.sim.base.opkEntries.length = hst.base.opkEntries.length := by
      rw [hBase]
      simp [eraseStateFgOpk, eraseOpkEntriesFg]
    have hOpkAny : stA.st1.sim.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) =
        hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) := by
      rw [hBase]
      exact any_idx_eraseOpkEntriesFg S oIdx (u.val, j.val, o.val) hst.base.opkEntries
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh4 fgGenOPKActivePure
      fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk fgKeyIndStepPureOpk fgGenOPKPureOpk nextActiveStateDh4
          isInitiateOpkQuery
    dsimp only [StateT_run_mk, Bool.false_eq_true, ↓reduceIte]
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · have hBeq := genOPK_beq_stepOpkSlot opkOrd u j o hst hV hAny
      dsimp only [oIdx]
      simp only [hOpkAny.trans hAny, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hOpkLen, hBeq, bind_assoc,
          pure_bind]
    · simp [hOpkAny.trans hAny]
  | initiateOPK u i bundle =>
    have hSessAny : stA.st1.sim.base.sessions.any (fun e => e.sid == .sendOPK u i) =
        hst.base.sessions.any (fun e => e.sid == .sendOPK u i) := by
      rw [hBase]
      exact any_sid_eraseSessionsFg sIdx (.sendOPK u i) hst.base.sessions
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh4 fgInitiateActivePure
      fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk fgKeyIndStepPureOpk fgKeyIndStepPure nextActiveStateDh4
          isInitiateOpkQuery
    dsimp only [StateT_run_mk, ↓reduceIte]
    rw [fgRunInitiateActivePure_eq_fgRunInitiatePure P P.isValidDhTriple false true sOpkOrd sIdx S b.q_total U true
      (.sendOPK u i) u bundle stA.st1.sim stA.sendOpkCnt (fun hG hAnySim => by
        simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
        have hOpkSome : bundle.opkB?.isSome = true := by cases hO : bundle.opkB? <;> simp_all
        rw [hCntEq, initiateOPK_beq_stepSessOpkSlot sOpkOrd u i bundle hst hOpkSome (hSessAny.symm.trans
            hAnySim)])]
    cases bundle.opkB?.isNone <;> simp
  | initiateNoOPK u i bundle =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh4 fgInitiateActivePure
      fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk fgKeyIndStepPureOpk fgKeyIndStepPure nextActiveStateDh4
          isInitiateOpkQuery
    dsimp only [StateT_run_mk, Bool.false_eq_true, ↓reduceIte]
    rw [fgRunInitiateActivePure_eq_fgRunInitiatePure P P.isValidDhTriple false true sOpkOrd sIdx S b.q_total U
        false
      (.sendNoOPK u i) u bundle stA.st1.sim stA.sendOpkCnt (fun _ _ => by
        dsimp only [sIdx]
        simp [sendNoOPK_beq_stepSessOpkSlot sOpkOrd u i bundle hst])]
    cases bundle.opkB?.isSome <;> simp
  | acceptOPK _ _ _ _ =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh4 fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk
      fgKeyIndStepPureOpk nextActiveStateDh4 isInitiateOpkQuery; simp
  | _ =>
    unfold fgKeyInd1KeyActiveStepPure activeParamsDh4 fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk
      fgKeyIndStepPureOpk fgKeyIndStepPure nextActiveStateDh4 isInitiateOpkQuery; simp

private theorem fgStepCoupling_dh4Ord_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sOpkOrd opkOrd : Nat) (uSk vSk : Bytes)
    (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (q : KeyIndQuery S) (rem : Nat)
    (hst : KeyIndFgCutoffState S) (stA : FgKeyInd1KeyActiveSimState S) (hV : MiniValid S hst.base)
    (hDead : deadDh4 P (sessOpkSlotAtOrd S hst.base sOpkOrd) (opkSlotAtOrd S hst.base opkOrd) (P.x25519Base vSk)
        hst = false)
    (hRel : FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk huSk hvSk (rem + 1) hst stA)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeyActiveSimState S → ProbComp Bool)
    (hCont : ∀ r hst' stA', MiniValid S hst'.base →
      deadDh4 P (sessOpkSlotAtOrd S hst'.base sOpkOrd) (opkSlotAtOrd S hst'.base opkOrd) (P.x25519Base vSk) hst' =
          false →
      FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk huSk hvSk rem hst' stA' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, stA')] {true})
    (hDeadCont : ∀ r hst', MiniValid S hst'.base →
      deadDh4 P (sessOpkSlotAtOrd S hst'.base sOpkOrd) (opkSlotAtOrd S hst'.base opkOrd) (P.x25519Base vSk) hst' =
          true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeyActiveSimImpl (activeParamsDh4 b (P.x25519Base uSk) (P.x25519Base vSk) sOpkOrd opkOrd)
          P uSk P.isValidDhTriple S b.q_total q).run stA >>= k2] {true} := by
  let sIdx := stepSessOpkSlot sOpkOrd q hst
  let oIdx := stepOpkSlot opkOrd q hst
  let lhsRun := (pqxdhKeyIndFgPreImpl1KeyOpk sIdx oIdx (some uSk) (some vSk) S P q).run hst
  have hRunEq := pqxdhKeyIndFgPreImpl1KeyOrdOpk_run_eq sOpkOrd opkOrd uSk vSk P q hst hV
  rw [hRunEq, show (fgKeyInd1KeyActiveSimImpl
      (activeParamsDh4 b (P.x25519Base uSk) (P.x25519Base vSk) sOpkOrd opkOrd)
      P uSk P.isValidDhTriple S b.q_total q).run stA =
      ((fgKeyInd1KeySimImplOpk P uSk P.isValidDhTriple sIdx oIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk)
          q).run stA.st1 >>=
        fun p => pure (p.1, nextActiveStateDh4 q stA p.2)) from
    fgKeyInd1KeyActiveStepPure_dh4_eq b sOpkOrd opkOrd P hP uSk vSk huSk hvSk q rem hst stA hV hRel, bind_assoc]
  let k1Supp : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool :=
    open scoped Classical in fun x => if x ∈ support lhsRun then k1 x else pure false
  rw [OracleComp.evalDist_bind_congr_of_support lhsRun k1 k1Supp (fun x hx => by simp [k1Supp, hx])]
  have hInvPre :=
      fgSimInvDh4_1Key_retarget hRel.1 (stepSessOpkSlot_retarget_pre sOpkOrd q hst hV) (stepOpkSlot_retarget_pre
          opkOrd q hst hV)
  exact fgStepCoupling_dh4_1Key S b P hP sIdx oIdx uSk vSk huSk hvSk q rem hst stA.st1
    ((deadDh4_retarget P _ _ _ _ _ hst (stepSessOpkSlot_retarget_pre sOpkOrd q hst hV)
        (stepOpkSlot_retarget_pre opkOrd q hst hV)).symm.trans hDead)
    hInvPre k1Supp (fun p => k2 (p.1, nextActiveStateDh4 q stA p.2))
    (fun r hst' st1' hDF' hInv' => by
      by_cases hx : (r, hst') ∈ support lhsRun
      · simp only [k1Supp, hx, ↓reduceIte]
        rcases pqxdhKeyIndFgPreImpl1KeyOrdOpk_step_props sOpkOrd opkOrd uSk vSk P q hst hV (r,
            hst') (hRunEq ▸ hx) with
          ⟨hV', hSpkStep, hRetOpk, hRetSess, hOpkCntStep⟩
        have hSLPre : stA.st1.sim.base.sessions.length = hst.base.sessions.length := by
          rw [hInvPre.1]
          simp [eraseStateFgOpk, eraseSessionsFg]
        have hSLPost : st1'.sim.base.sessions.length = hst'.base.sessions.length := by
          rw [hInv'.1]
          simp [eraseStateFgOpk, eraseSessionsFg]
        exact hCont r hst' _ hV' ((deadDh4_retarget P _ _ _ _ _ hst' hRetSess hRetOpk).symm.trans hDF')
          ⟨by rw [show (nextActiveStateDh4 q stA st1').st1 = st1' by unfold nextActiveStateDh4; split_ifs <;> rfl]
              exact fgSimInvDh4_1Key_retarget hInv' hRetSess hRetOpk,
           by unfold nextActiveStateDh4; split_ifs <;> exact hRel.2.1,
           by unfold nextActiveStateDh4; rw [hOpkCntStep, hSLPre, hSLPost, hRel.2.2.1]; cases isInitiateOpkQuery q <;> simp,
           by have := hRel.2.2.2; dsimp only at hSpkStep; omega⟩
      · simp [k1Supp, hx])
    (fun r hst' hDT' => by
      by_cases hx : (r, hst') ∈ support lhsRun
      · simp only [k1Supp, hx, ↓reduceIte]
        rcases pqxdhKeyIndFgPreImpl1KeyOrdOpk_step_props sOpkOrd opkOrd uSk vSk P q hst hV (r,
            hst') (hRunEq ▸ hx) with ⟨hV', _, hRetOpk, hRetSess, _⟩
        exact hDeadCont r hst' hV' ((deadDh4_retarget P _ _ _ _ _ hst' hRetSess hRetOpk).symm.trans hDT')
      · simp [k1Supp, hx])

/-- Creation-order per-ordinal `GapDhWithSign` bound for Leg `DH4` (`EK_A` at OPK-initiator
    ordinal `sOpkOrd`, `OPK_B` at `opkOrd`) against
    `fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A`. -/
theorem prob_badKeyIndFgDh4OrdAt_1Key_le_gapDhWithSign_active
    (S : Setup) (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (A : BoundedAdv (KeyIndAdversary S) b)
    {sOpkOrd opkOrd : Nat} (_hsOrd : sOpkOrd < activeSendOpkCount S b.q_on)
    (_hoOrd : opkOrd < activeOpkCount S b.q_on) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd x.2.2.base x.2.2.advRoLog)]
        {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8
        (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A) := by
  unfold GapDhWithSignReal GapDhWithSign
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← evalDist_runKeyIndFgSim1Key_eq_preSample_ord_dh4 sOpkOrd opkOrd P A.1
        (fun x => pure (badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd x.2.2.base x.2.2.advRoLog)),
      gapDhWithSignExp_fgKeyInd1KeyGapDhActiveAdvAtOpk_eq]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun uSk huSk =>
    evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun vSk hvSk =>
    evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have huLen := length_of_mem_support_sampleScalar32 huSk
  have hvLen := length_of_mem_support_sampleScalar32 hvSk
  exact evalDist_simulateQ_le_of_step_or_dead_inv (fun s1 => MiniValid S s1.base)
    (fun s1 => deadDh4 P (sessOpkSlotAtOrd S s1.base sOpkOrd) (opkSlotAtOrd S s1.base opkOrd) (P.x25519Base vSk)
        s1)
    (FgActiveRelDh4 S b P hP sOpkOrd opkOrd uSk vSk huLen hvLen)
    (pqxdhKeyIndFgPreImpl1KeyOrdOpk sOpkOrd opkOrd (some uSk) (some vSk) S P)
    (fgKeyInd1KeyActiveSimImpl (activeParamsDh4 b (P.x25519Base uSk) (P.x25519Base vSk) sOpkOrd opkOrd) P uSk
        P.isValidDhTriple S b.q_total)
    (fun q s1 hV x hx => (pqxdhKeyIndFgPreImpl1KeyOrdOpk_step_props sOpkOrd opkOrd uSk vSk P q s1 hV x hx).1)
    (fun q s1 hV hD x hx =>
        pqxdhKeyIndFgPreImpl1KeyOrdOpk_preserves_deadDh4Ord sOpkOrd opkOrd uSk vSk P q s1 hV hD x hx)
    (fun q rem s1 s2 hV hDF hRel k1 k2 hCont hDeadCont =>
      fgStepCoupling_dh4Ord_1Key S b P hP sOpkOrd opkOrd uSk vSk huLen hvLen q rem s1 s2 hV hDF hRel k1 k2 hCont
          hDeadCont)
    (fun x => pure (badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd x.2.base x.2.advRoLog))
    (fun x => pure (P.pow8
        (pureExtractCdh4FromAdvRoLog P.isValidDhTriple b.q_total (P.x25519Base uSk) (P.x25519Base vSk)
      x.2.st1.sim.advRoLog) == P.pow8 (P.x25519 uSk (P.x25519Base vSk))))
    (fun _ s1 _ hD =>
        by unfold badKeyIndFgDh4OrdAt; simp [badKeyIndFgDh4At_eq_false_of_deadDh4 P b.q_ro _ _ (P.x25519Base vSk) s1 hD])
    (fun a rem s1 s2 _ hDF hRel => by
      unfold badKeyIndFgDh4OrdAt
      exact fgSimInvDh4_terminal_le S b P hP b.q_ro _ _ uSk vSk huLen hvLen a rem s1 s2.st1.sim hDF hRel.1)
    A.1.run b.q_total A.2.2.2.2.1 (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeyActiveSimState.empty S b secb)
    (miniValid_empty S secb)
    ⟨fgSimInvDh4_1Key_empty S b P hP _ _ uSk vSk huLen hvLen secb, rfl, rfl,
     by simp [KeyIndFgCutoffState.empty, KeyIndState.empty]⟩

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLeg4Alt
