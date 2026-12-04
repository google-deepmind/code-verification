/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep -- proof-setup: allow-public-import DetNonQuery and reg_ne_of_val / capReg_val appear in public helper signatures and exported macro
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon -- proof-setup: allow-public-import kiKindGuardCode, regKi*, kiReg_ne_isSavedBelow appear in public gadget signatures
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import pqPrimAnsBudget appears in public theorem signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx appears in public theorem signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import loadBoolForStageCode, loadGQWordsAtStageBankCode appear in public gadget signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose -- proof-setup: allow-public-import extractBoolBitCode appears in public gadget signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import CoupPure appears in public theorem signatures
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Mathlib.Tactic.Ring

/-!
# Shared KeyInd Closer Execution & Coupling Helpers (`AutoFlatlinkKiClose`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Factorizes the execution gadgets, saved-register frame lemmas, potential-drop arithmetic,
halting-from-coupling lemmas, and honest-oracle coupling extraction shared across
`FlatKeyIndClose1Exec`, `FlatKeyIndClose2Exec`, and `FlatKeyIndClose2Link`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep ShortAnsAt decodeOrDefault
  evalRAMPhase packBits ramInstrPreCost ramKindIO ramLoad ramRunHaltsAt ramRunPhase ramRunWithin
  ramStep ramStepWithin restrictAnsAt runnerIOK specAnsAt stepFuel supportAnsAt unpackWords
  wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery Setup primSpec)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (primAnsBudget ramWireMin)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt ramExec ramExec_det_halt
  ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ShortAnsNonemptyAt capReg
  capReg_ne_fA capReg_ne_fR exec_bin exec_branch_eq_false exec_branch_eq_true
  exec_branch_lt_false exec_branch_lt_true exec_const exec_jump fA fR fR_injective fR_ne_fA
  linkRegs packBits_length queryDispatchCode queryDispatchLen ramRunHaltsAt_of_supportAnsAt
  regALen regAOut regAPtr regBank regCur regOne regOutLen regOutPtr regPaused regRetIdx regSrcB
  regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support sysReg sysReg_ne_fA
  sysReg_ne_fR wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (card_le_of_forall_lt restrictHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure np_ramRunHaltsAt_iff)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec primHubTailCode)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv bankSz embStage
  hrChain hubBuf1Addr hubBuf2Addr rChain sBit slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_exec loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_exec
  stepFuel_le_tStep)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val reg_not_mem_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (kiKindGuardCode
  kiKindGuardCode_exec kiReg_ne_isSavedBelow ki_fits_of_lt_64 ki_stageBank_bounds
  mkGInv_frame_caps regKi3 regKiDdhRem regKiFuel regKiMask regKiMode regKiPrimRem regKiRem0
  regKiRem1 regKiSaveOut regKiSavePh regKiSigRem regKiWSub1 sBit_val)

local macro "kic_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiPrimRem, regKiSigRem, regKiDdhRem,
      regKiSaveOut, regKiSavePh, regKiMode, regKi3, regKiMask, regKiWSub1, sBit, embStage,
      capReg_val, sysReg, fR, fA, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

/-! ## §1. Support, Halting, Coupling & Arithmetic Helpers -/

theorem pqPrimAnsBudget_eq_primAnsBudget : pqPrimAnsBudget = primAnsBudget := by
  funext q; cases q <;> rfl

theorem restrictHonest_eq_unbounded {ι : Type} {spec : OracleSpec ι}
    (honestW : (q : spec.Domain) → spec.Range q → Prop) :
    Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly.restrictHonest honestW =
      restrictHonest honestW := by
  funext q; rcases q with u | q <;> rfl

theorem update_sub1_le {k i : Fin 2} {f g : Fin 2 → ℕ} (h0 : f 0 ≤ g 0) (h1 : f 1 ≤ g 1) :
    Function.update f k (f k - 1) i ≤ g i := by
  by_cases h : i = k
  · subst h; rw [Function.update_self]; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;> omega
  · rw [Function.update_of_ne h]; fin_cases i <;> assumption

theorem wordsFor_pos_of_pos {w m : ℕ} (hw : 0 < w) (hm : 1 ≤ m) : 1 ≤ wordsFor w m := by
  unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw

theorem decode_sum_prefix {α β : Type} [BitCodec α] [BitCodec β] :
    ∀ {bs : List Bool} {x : α ⊕ β} {rem : List Bool},
      BitCodec.decode (α := α ⊕ β) bs = some (x, rem) →
      match x with
      | .inl a => ∃ rest, bs = false :: rest ∧ BitCodec.decode (α := α) rest = some (a, rem)
      | .inr b => ∃ rest, bs = true :: rest ∧ BitCodec.decode (α := β) rest = some (b, rem) := by
  intro bs x rem h
  cases bs with
  | nil => simp [BitCodec.decode] at h
  | cons b rest =>
      cases b <;> (
        simp only [BitCodec.decode, Option.map_eq_some_iff] at h
        obtain ⟨⟨v, r⟩, hDec, hEq⟩ := h; injection hEq with hx hr; subst hx; subst hr
        exact ⟨rest, rfl, hDec⟩)

theorem writeWords_snoc2 (m : ℕ → ℕ) (base : ℕ) (ws : List ℕ) (x : ℕ) :
    writeWords m base (ws ++ [x]) = Function.update (writeWords m base ws) (base + ws.length) x := by
  funext a
  by_cases ha : a = base + ws.length
  · subst ha; rw [Function.update_self]
    simpa [List.getElem_append_right (le_refl _)] using writeWords_in m base (ws ++ [x]) ws.length (by simp)
  · rw [Function.update_of_ne ha]
    by_cases hlt : base ≤ a ∧ a < base + ws.length
    · have h1 := writeWords_in m base (ws ++ [x]) (a - base) (by rw [List.length_append]; omega)
      have h2 := writeWords_in m base ws (a - base) (by omega)
      rw [show base + (a - base) = a by omega] at h1 h2; rw [h1, h2, List.getElem_append_left (by omega)]
    · rw [writeWords_out m base (ws ++ [x]) a (by simp; omega), writeWords_out m base ws a (by omega)]

theorem mkLoad_of_le_ramWireMin {r w slotWords : ℕ} (G_geom : BankGeom w slotWords)
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (snap : RAMSnapshot r) (bs : List Bool) (hLen : bs.length ≤ ramWireMin) :
    ∃ c₀ : RAMCfg r, ramLoad w snap bs = some c₀ := by
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by omega
  have hFitB : Fits w bs.length := by
    have : ramWireMin < 2 ^ 64 := by unfold ramWireMin; decide
    exact ki_fits_of_lt_64 hw64 (by omega)
  have hFitWs : Fits w ((packBits w bs).length + 1) := by
    rw [packBits_length hw0]; have := wordsFor_mono w hLen; have := G_geom.pow_eq; unfold Fits; omega
  exact ⟨_, by unfold ramLoad; simp only [hFitB, hFitWs, and_self, ↓reduceIte]; rfl⟩

theorem ramRunWithin_time_le_maxTime {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (out : List Bool) (c_end : RAMCfg r),
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
      c_end.time ≤ maxTime
  | 0, _, _, _, hMem => by simp [ramRunWithin] at hMem
  | fuel + 1, c, out, c_end, hMem => by
      dsimp only [ramRunWithin, ramStepWithin] at hMem
      cases hp : p[c.pc]? with
      | none => simp [hp] at hMem
      | some instr =>
          simp only [hp] at hMem
          split_ifs at hMem with hPre
          · rw [mem_support_bind_iff] at hMem; obtain ⟨step, hStepIn, hCont⟩ := hMem
            rw [mem_support_bind_iff] at hStepIn; obtain ⟨s', _, hs'⟩ := hStepIn
            cases s' with
            | fault => simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs'; simp at hCont
            | halt o' c' =>
                dsimp only at hs'; split_ifs at hs' with hLe
                · simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs'
                  simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hCont
                  rcases hCont with ⟨_, rfl⟩; exact hLe
                · simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs'; simp at hCont
            | next c' =>
                dsimp only at hs'; split_ifs at hs' with hLe
                · simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs'
                  exact ramRunWithin_time_le_maxTime fuel c' out c_end hCont
                · simp only [support_pure, Set.mem_singleton_iff] at hs'; subst hs'; simp at hCont
          · simp at hMem

theorem ramExec_time_le_maxTime {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {out : List Bool} {c_end : RAMCfg r}
    (hMem : some (out, c_end) ∈ support (ramExec (spec := spec) w p maxTime c)) :
    c_end.time ≤ maxTime := by
  by_cases hT : c.time ≤ maxTime
  · rw [← ramRunWithin_eq_ramExec w p maxTime (maxTime - c.time) c (by omega)] at hMem
    exact ramRunWithin_time_le_maxTime _ c out c_end hMem
  · rw [← ramRunWithin_eq_ramExec w p maxTime 0 c (by omega)] at hMem; simp [ramRunWithin] at hMem

theorem ramRunWithin_queries_le_of_qb2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) (Q : ℕ),
      IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c)
        (fun q : (unifSpec + spec).Domain => q.isRight = true) Q →
      ∀ (out : List Bool) (c_end : RAMCfg r),
        some (out, c_end) ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c) →
        c_end.queries ≤ c.queries + Q
  | 0, _, _, _, _, _, hMem => by simp [ramRunWithin] at hMem
  | fuel + 1, c, Q, hQB, out, c_end, hMem => by
      have hPureStep : ∀ (s : RAMStep r), ramStep (spec := spec) w RAMMacros.none p c = pure s →
          (∀ c', s = .next c' → c'.queries = c.queries) →
          (∀ o' c', s = .halt o' c' → c'.queries = c.queries) → c_end.queries ≤ c.queries + Q := by
        intro s hs hN hH; dsimp only [ramRunWithin, ramStepWithin] at hQB hMem
        cases hp : p[c.pc]? with
        | none => simp [hp] at hMem
        | some instr =>
            simp only [hp] at hQB hMem; split_ifs at hQB hMem with hPre
            · rw [hs, pure_bind] at hQB hMem
              cases s with
              | fault => simp at hMem
              | halt o' c' =>
                  have hq := hH o' c' rfl; dsimp only at hMem; split_ifs at hMem with hPost
                  · simp only [pure_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hMem
                    rcases hMem with ⟨_, rfl⟩; omega
                  · simp at hMem
              | next c' =>
                  have hq := hN c' rfl; dsimp only at hQB hMem; split_ifs at hQB hMem with hPost
                  · simp only [pure_bind] at hQB hMem
                    have := ramRunWithin_queries_le_of_qb2 fuel c' Q hQB out c_end hMem; omega
                  · simp at hMem
            · simp at hMem
      cases hp0 : p[c.pc]? with
      | none => exact hPureStep .fault (by simp [ramStep, hp0]) (by rintro _ ⟨⟩) (by rintro _ _ ⟨⟩)
      | some instr =>
          cases instr with
          | rand d s =>
              dsimp only [ramRunWithin, ramStepWithin] at hQB hMem; rw [hp0] at hQB hMem; dsimp only at hQB hMem
              split_ifs at hQB hMem with hPre
              · dsimp only [ramStep] at hQB hMem; rw [hp0] at hQB hMem; simp only [bind_assoc] at hQB hMem
                obtain ⟨_, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
                rw [mem_support_bind_iff] at hMem; obtain ⟨v, _, hMemV⟩ := hMem
                have hQBV := hn v; simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hQBV
                by_cases hFitV : Fits w v.val
                · simp only [hFitV, ↓reduceIte, pure_bind] at hQBV hMemV
                  split_ifs at hQBV hMemV with hPost
                  · simp only [pure_bind] at hQBV hMemV; exact ramRunWithin_queries_le_of_qb2 fuel _ Q hQBV out c_end hMemV
                  · simp at hMemV
                · simp [hFitV] at hMemV
              · simp at hMem
          | query ptr len outR outLen =>
              dsimp only [ramRunWithin, ramStepWithin] at hQB hMem; rw [hp0] at hQB hMem; dsimp only at hQB hMem
              split_ifs at hQB hMem with hPre
              · dsimp only [ramStep] at hQB hMem; rw [hp0] at hQB hMem; dsimp only at hQB hMem
                split_ifs at hQB hMem with hFitIn
                · cases hDec : BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
                  | none => simp [hDec] at hMem
                  | some qr =>
                      rcases qr with ⟨q, rem⟩; simp only [hDec, bind_assoc] at hQB hMem
                      obtain ⟨hPos, hn⟩ := (isQueryBoundP_query_bind_iff _ _ _ _).1 hQB
                      have hQPos : 0 < Q := hPos.resolve_left (by simp)
                      rw [mem_support_bind_iff] at hMem; obtain ⟨ans, _, hMemA⟩ := hMem
                      have hQBA := hn ans; simp only [Sum.isRight_inr, ↓reduceIte] at hQBA
                      split_ifs at hQBA hMemA with hFitOut
                      · simp only [pure_bind] at hQBA hMemA; split_ifs at hQBA hMemA with hPost
                        · simp only [pure_bind] at hQBA hMemA
                          have hIH := ramRunWithin_queries_le_of_qb2 fuel _ (Q - 1) hQBA out c_end hMemA; dsimp only at hIH; omega
                        · simp at hMemA
                      · simp at hMemA
                · simp at hMem
              · simp at hMem
          | _ =>
              have hStep : ∃ s : RAMStep r, ramStep (spec := spec) w RAMMacros.none p c = pure s ∧
                  (∀ c', s = .next c' → c'.queries = c.queries) ∧
                  (∀ o' c', s = .halt o' c' → c'.queries = c.queries) := by
                unfold ramStep; rw [hp0]
                repeat (first | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl, by rintro _ _ ⟨⟩; rfl⟩
                              | exact ⟨_, rfl, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩; rfl⟩
                              | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl, by rintro _ _ ⟨⟩⟩
                              | exact ⟨_, rfl, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩⟩
                              | (dsimp only [RAMMacros.none]; split_ifs) | simp only [ite_self])
              obtain ⟨s, hs, hN, hH⟩ := hStep; exact hPureStep s hs hN hH

theorem isQueryBoundP_bind_fst {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (m : OracleComp spec α) (f : α → OracleComp spec β)
    (P : ι → Prop) [DecidablePred P] (k : ℕ) (h : IsQueryBoundP (m >>= f) P k) :
    IsQueryBoundP m P k := by
  induction m using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at h; rw [isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun v => ih v _ (h.2 v)⟩

theorem isQueryBoundP_map_of {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {m : OracleComp spec α} {P : ι → Prop} [DecidablePred P] {k : ℕ}
    (f : α → β) (h : IsQueryBoundP m P k) : IsQueryBoundP (f <$> m) P k := by
  induction m using OracleComp.inductionOn generalizing k with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at h; rw [map_eq_bind_pure_comp, bind_assoc, isQueryBoundP_query_bind_iff]
      exact ⟨h.1, fun v => by rw [← map_eq_bind_pure_comp]; exact ih v (h.2 v)⟩

theorem coupPure_trans {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β γ : Type}
    {R₁ : α → β → Prop} {R₂ : β → γ → Prop}
    {x : OracleComp spec α} {y : OracleComp spec β} {z : OracleComp spec γ}
    (h₁ : CoupPure R₁ x y) (h₂ : CoupPure R₂ y z) :
    CoupPure (fun a c => ∃ b, R₁ a b ∧ R₂ b c) x z := by
  obtain ⟨J₁, rfl, hy₁, hR₁⟩ := h₁; obtain ⟨J₂, hy₂, rfl, hR₂⟩ := h₂
  have hAux : ∀ (A : OracleComp spec (α × β)) (B : OracleComp spec (β × γ)),
      (∀ p ∈ support A, R₁ p.1 p.2) → (∀ q ∈ support B, R₂ q.1 q.2) →
      Prod.snd <$> A = Prod.fst <$> B →
      CoupPure (fun a c => ∃ b, R₁ a b ∧ R₂ b c) (Prod.fst <$> A) (Prod.snd <$> B) := by
    intro A; induction A using OracleComp.inductionOn with
    | pure p =>
        intro B hA hB hEq
        cases B with
        | pure q =>
            change PFunctor.FreeM.pure p.2 = PFunctor.FreeM.pure q.1 at hEq; injection hEq with hpq
            exact ⟨pure (p.1, q.2), by simp, by simp, fun r hr => by
              simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
              exact ⟨p.2, hA p (by simp), hpq ▸ hB q (by simp)⟩⟩
        | queryBind t' m₂ =>
            change PFunctor.FreeM.pure p.2 = OracleComp.queryBind (spec := spec) t' (fun v => Prod.fst <$> m₂ v) at hEq
            nomatch hEq
    | query_bind t m₁ ih =>
        intro B hA hB hEq
        cases B with
        | pure q =>
            change OracleComp.queryBind (spec := spec) t (fun v => Prod.snd <$> m₁ v) = PFunctor.FreeM.pure q.1 at hEq
            nomatch hEq
        | queryBind t' m₂ =>
            change OracleComp.queryBind (spec := spec) t (fun v => Prod.snd <$> m₁ v) =
              OracleComp.queryBind (spec := spec) t' (fun v => Prod.fst <$> m₂ v) at hEq
            injection hEq with ht hm; subst ht
            have hm' : (fun v => Prod.snd <$> m₁ v) = (fun v => Prod.fst <$> m₂ v) := eq_of_heq hm
            have hSub : ∀ v : spec.Range t, ∃ Jv : OracleComp spec (α × γ),
                Prod.fst <$> Jv = Prod.fst <$> m₁ v ∧ Prod.snd <$> Jv = Prod.snd <$> m₂ v ∧
                ∀ r ∈ support Jv, ∃ b, R₁ r.1 b ∧ R₂ b r.2 := fun v =>
              ih v (m₂ v)
                (fun p hp => hA p (by rw [mem_support_bind_iff]; exact ⟨v, by simp, hp⟩))
                (fun q hq => hB q (by
                  change q ∈ support (liftM (OracleSpec.query (spec := spec) t) >>= m₂)
                  rw [mem_support_bind_iff]; exact ⟨v, by simp, hq⟩))
                (congrFun hm' v)
            refine ⟨OracleComp.queryBind (spec := spec) t (fun v => Classical.choose (hSub v)), ?_, ?_, ?_⟩
            · exact congrArg (OracleComp.queryBind (spec := spec) t) (funext fun v => (Classical.choose_spec (hSub v)).1)
            · exact congrArg (OracleComp.queryBind (spec := spec) t) (funext fun v => (Classical.choose_spec (hSub v)).2.1)
            · intro r hr
              change r ∈ support (liftM (OracleSpec.query (spec := spec) t) >>= fun v => Classical.choose (hSub v)) at hr
              rw [mem_support_bind_iff] at hr; obtain ⟨v, _, hv⟩ := hr
              exact (Classical.choose_spec (hSub v)).2.2 r hv
  exact hAux J₁ J₂ hR₁ hR₂ (hy₁.trans hy₂.symm)

theorem ramPhaseHaltsStepAt_of_coup_noQ {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    {c₀ : RAMCfg r} (hNE : ShortAnsNonemptyAt spec ansBudget) (hLoad : ramLoad w snap bs = some c₀)
    (hQB : IsQueryBoundP (evalRAMPhase (spec := spec) w RAMMacros.none p T snap bs)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q)
    (hExec : ∀ o ∈ supportAnsAt (spec := spec) ansBudget (ramExec (spec := spec) w p T c₀),
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ T ∧
        (∀ a ∈ c_end.touched, a < S) ∧ post out ⟨c_end.data, c_end.touched⟩) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget (fun _ => True) post snap bs := by
  have hZero : c₀.time = 0 ∧ c₀.queries = 0 := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad; cases hLoad; exact ⟨rfl, rfl⟩
  have hQBRW : IsQueryBoundP (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀)
      (fun q : (unifSpec + spec).Domain => q.isRight = true) Q := by
    unfold evalRAMPhase at hQB
    have h1 := isQueryBoundP_bind_fst _ _ _ _ hQB
    rw [ramRunPhase_eq_ramExec, hLoad] at h1; rwa [ramRunWithin_eq_ramExec w p T T c₀ (by omega)]
  refine ⟨c₀, hLoad, (np_ramRunHaltsAt_iff ..).1 ?_⟩
  refine ramRunHaltsAt_of_supportAnsAt spec hNE (fun _ _ => trivial) fun o ho => ?_
  have hoMem : o ∈ support (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀) :=
    supportAnsAt_subset_support ansBudget _ ho
  rw [ramRunWithin_eq_ramExec w p T T c₀ (by omega)] at ho
  obtain ⟨out, c_end, rfl, ht, hlt, hp⟩ := hExec o ho
  have hq : c_end.queries ≤ Q := by have := ramRunWithin_queries_le_of_qb2 T c₀ Q hQBRW out c_end hoMem; omega
  exact ⟨out, c_end, rfl, ht, hq, card_le_of_forall_lt hlt, hp, trivial⟩

theorem stepFuel_le_perKind2 {S : Setup} (tBase : ℕ) (tK : List ℕ) (w n : ℕ)
    (hLenK : tK.length = 2) {kq : KeyIndQuery S} (hFit : (BitCodec.encode kq).length ≤ n) :
    stepFuel w tBase tK (keyIndGame S) kq ≤ tK.getD (keyIndQueryKind kq).val 0 + ramKindIO w n := by
  unfold stepFuel ramKindIO
  cases hL : tK with
  | nil => rw [hL] at hLenK; simp at hLenK
  | cons hd tl =>
      have hkLt : (keyIndQueryKind kq).val < (hd :: tl).length := by rw [← hL, hLenK]; exact (keyIndQueryKind kq).isLt
      have hGet : (hd :: tl).getD (keyIndQueryKind kq).val tBase = (hd :: tl).getD (keyIndQueryKind kq).val 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt]
      change min _ ((hd :: tl).getD (keyIndQueryKind kq).val tBase + _) ≤ _
      rw [hGet]; refine le_trans (Nat.min_le_right _ _) ?_
      have hMul := Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right (Nat.div_le_div_right (c := w) hFit) 1)
      change _ + runnerIOK * ((BitCodec.encode kq).length / w + 1) ≤ _; omega

/-- Extract exact equality `lhs = sem` from a `CoupPure` between an `Option (List Bool × _)`
machine execution and `some <$> sem`, when every supported pair decodes to `y' = y`. -/
theorem kiClose_honest_eq_of_coup_some {ι : Type} {spec : OracleSpec.{0, 0} ι} {α Out : Type}
    [BitCodec Out] {dOut : Out}
    {mExec : OracleComp spec (Option (List Bool × α))}
    {sem : OracleComp spec Out}
    (hCoup : CoupPure
      (fun o_L o_sem => ∃ outBits a y' rem, o_L = some (outBits, a) ∧
        BitCodec.decode (α := Out) outBits = some (y', rem) ∧ ∀ y, o_sem = some y → y' = y)
      mExec (some <$> sem)) :
    ((fun o => match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$> mExec) = sem := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoup
  have hLHS : ((fun o => match o with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$> mExec) =
      (fun pr => match pr.1 with | some (bs, _) => decodeOrDefault dOut bs | none => dOut) <$> J := by
    rw [← hJ1, Functor.map_map]
  have hRHS : sem = (fun pr => match pr.2 with | some y => y | none => dOut) <$> J := by
    have hMap : (fun oy : Option Out => match oy with | some y => y | none => dOut) <$> (some <$> sem) = sem := by
      simp [Functor.map_map]
    rw [← hMap, ← hJ2, Functor.map_map]
  rw [hLHS, hRHS, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support J fun pr hpr => ?_
  obtain ⟨outBits, _, y', rem, hO1, hDec, hEqY⟩ := hJR pr hpr
  have hMem2 : pr.2 ∈ support (some <$> sem) := by rw [← hJ2, support_map]; exact ⟨pr, hpr, rfl⟩
  rw [support_map, Set.mem_image] at hMem2; obtain ⟨y, _, hEq⟩ := hMem2
  dsimp only [Function.comp_apply]; rw [hO1, ← hEq]; dsimp only [decodeOrDefault]; rw [hDec, hEqY y hEq.symm]

/-! ## §2. Saved-Register Frame, Memory & Potential-Drop Helpers -/

theorem isSavedBelow_ne_sys {r_A d : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (hS : IsSavedBelow d rg) (m : ℕ) (hm : m < 22) : rg ≠ sysReg m hm := fun hEq => by
  subst hEq; rcases hS with ⟨k0, hk0⟩ | ⟨i, _, hi⟩
  · exact sysReg_ne_fA m hm k0 hk0
  · exact sysReg_ne_fR m hm i hi

theorem isSavedBelow_ne_cap {r_A d : ℕ} {rg : Fin (linkRegs rChain r_A)}
    (hS : IsSavedBelow d rg) (cls : Fin 4) : rg ≠ capReg cls := fun hEq => by
  subst hEq; rcases hS with ⟨k0, hk0⟩ | ⟨i, _, hi⟩
  · exact capReg_ne_fA cls k0 hk0
  · exact capReg_ne_fR cls i hi

theorem isSavedBelow_ne_emb {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {rg : Fin (linkRegs rChain r_A)} (hS : IsSavedBelow j.val rg) (i : Fin rR) :
    rg ≠ fR (embStage j hr₀ i) := by
  rcases hS with ⟨k0, rfl⟩ | ⟨i', hi', rfl⟩
  · exact (fR_ne_fA _ k0).symm
  · exact fR_injective.ne (by unfold embStage; simp [Fin.ext_iff]; omega)

theorem kiClose_saved_of_phase {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}
    (hFr : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regBank → rg ≠ regKiSavePh → rg ≠ regKiPrimRem → rg ≠ regKiSigRem → rg ≠ regKiDdhRem →
      (∀ cls : Fin 4, rg ≠ capReg cls) → (∀ i : Fin rR, rg ≠ fR (embStage j hr₀ i)) →
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur,
        regPaused, regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _) →
      c₂.data.regs rg = c₁.data.regs rg)
    (hj7 : j.val < 7) {rg : Fin (linkRegs rChain r_A)} (hS : IsSavedBelow j.val rg) :
    c₂.data.regs rg = c₁.data.regs rg :=
  hFr rg (isSavedBelow_ne_sys hS 3 (by decide))
    (kiReg_ne_isSavedBelow (k := 107) (by omega) (by decide) (by decide) hS)
    (kiReg_ne_isSavedBelow (k := 103) (by omega) (by decide) (by decide) hS)
    (kiReg_ne_isSavedBelow (k := 104) (by omega) (by decide) (by decide) hS)
    (kiReg_ne_isSavedBelow (k := 105) (by omega) (by decide) (by decide) hS)
    (isSavedBelow_ne_cap hS) (isSavedBelow_ne_emb hS)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
          isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
          isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
          isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
          kiReg_ne_isSavedBelow (k := 106) (by omega) (by decide) (by decide) hS⟩)

theorem kiClose_fR_of_phase {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}
    (hFr : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regBank → rg ≠ regKiSavePh → rg ≠ regKiPrimRem → rg ≠ regKiSigRem → rg ≠ regKiDdhRem →
      (∀ cls : Fin 4, rg ≠ capReg cls) → (∀ i : Fin rR, rg ≠ fR (embStage j hr₀ i)) →
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur,
        regPaused, regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _) →
      c₂.data.regs rg = c₁.data.regs rg)
    (m : ℕ) (hm : m < rChain) (h3 : m ≠ 103) (h4 : m ≠ 104) (h5 : m ≠ 105)
    (h6 : m ≠ 106) (h7 : m ≠ 107) (hLt : m < 128) :
    c₂.data.regs (fR ⟨m, hm⟩) = c₁.data.regs (fR ⟨m, hm⟩) :=
  hFr (fR ⟨m, hm⟩) (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))
    (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))
    (reg_ne_of_val (by kic_reg_val)) (fun cls => reg_ne_of_val (by kic_reg_val))
    (fun i => reg_ne_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))

theorem kiClose_stageMem_write {w : ℕ} (j : Fin 8) {m₁ m₂ m₀ : ℕ → ℕ} (ws : List ℕ)
    (hEq : ∀ u < bankSz w, m₁ (stageBank w j + u) = writeWords (fun m => m₂ (stageBank w j + m)) 0 ws u)
    (hOld : ∀ u < bankSz w, m₂ (stageBank w j + u) = m₀ u) :
    ∀ u < bankSz w, m₁ (stageBank w j + u) = writeWords m₀ 0 ws u := fun u hu => by
  rw [hEq u hu]
  by_cases hIn : u < ws.length
  · rw [← Nat.zero_add u, writeWords_in _ 0 _ u hIn, writeWords_in _ 0 _ u hIn]
  · rw [writeWords_out _ 0 _ u (by omega), writeWords_out _ 0 _ u (by omega)]; exact hOld u hu

theorem kiClose_stageMem_writeAt {w : ℕ} (j : Fin 8) {m₁ m₂ m₀ : ℕ → ℕ} (ws : List ℕ)
    (hEq : m₁ = writeWords m₂ (stageBank w j) ws)
    (hOld : ∀ u < bankSz w, m₂ (stageBank w j + u) = m₀ u) :
    ∀ u < bankSz w, m₁ (stageBank w j + u) = writeWords m₀ 0 ws u := fun u hu => by
  rw [hEq]
  by_cases hIn : u < ws.length
  · have h0 := writeWords_in m₀ 0 ws u hIn
    rw [Nat.zero_add] at h0; rw [writeWords_in _ (stageBank w j) _ u hIn, h0]
  · rw [writeWords_out _ (stageBank w j) _ (stageBank w j + u) (by omega),
      writeWords_out _ 0 _ u (by omega)]; exact hOld u hu

theorem kiClose_potDrop {S : Setup} {w n df tStep : ℕ} {tK : List ℕ}
    {qK : Fin 2 → ℕ} {cF fuel' : ℕ} {kRem : Fin 2 → ℕ} {kq : KeyIndQuery S}
    (hLenK : tK.length = 2) (hKqFit : (BitCodec.encode kq).length ≤ n)
    (hPos : kRem (keyIndQueryKind kq) ≠ 0) :
    let k := keyIndQueryKind kq
    let kRem' := Function.update kRem k (kRem k - 1)
    let perU := cF * (n + 21 * w + 60) + 39 * tStep + (270 + 8 * df) * max (qK 0) (qK 1)
    let perK : Fin 2 → ℕ := fun i =>
      cF * (n + 21 * w + 60) + 39 * (tK.getD i.val 0 + ramKindIO w n) + (270 + 8 * df) * qK i
    min (fuel' * perU) (kRem' 0 * perK 0 + kRem' 1 * perK 1) +
      (cF * (n + 21 * w + 60) + 39 * stepFuel w tStep tK (keyIndGame S) kq + (270 + 8 * df) * qK k) ≤
    min ((fuel' + 1) * perU) (kRem 0 * perK 0 + kRem 1 * perK 1) := by
  intro k kRem' perU perK
  have hStepU := stepFuel_le_tStep w tStep tK (keyIndGame S) kq
  have hStepK := stepFuel_le_perKind2 tStep tK w n hLenK hKqFit
  refine le_min ?_ ?_
  · refine le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) _) ?_
    rw [Nat.add_mul fuel' 1, Nat.one_mul]
    have hQK : qK k ≤ max (qK 0) (qK 1) := by
      rcases hk : k with ⟨_ | ⟨_ | _⟩, hkLt⟩; exact le_max_left _ _; exact le_max_right _ _; omega
    have := Nat.mul_le_mul_left (270 + 8 * df) hQK
    exact Nat.add_le_add_left (by dsimp only [perU]; omega) _
  · refine le_trans (Nat.add_le_add_right (Nat.min_le_right _ _) _) ?_
    have hKPos : 1 ≤ kRem k := by dsimp only [k]; omega
    have hKSum : kRem' 0 * perK 0 + kRem' 1 * perK 1 + perK k = kRem 0 * perK 0 + kRem 1 * perK 1 := by
      dsimp only [kRem']
      rcases hk : k with ⟨_ | ⟨_ | _⟩, hkLt⟩
      · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl; rw [hk, h0] at hKPos; rw [h0]
        simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        obtain ⟨m, hm⟩ : ∃ m, kRem 0 = m + 1 := ⟨kRem 0 - 1, by omega⟩; rw [hm, Nat.add_sub_cancel, Nat.succ_mul]; omega
      · have h1 : (⟨1, hkLt⟩ : Fin 2) = 1 := rfl; rw [hk, h1] at hKPos; rw [h1]
        simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
        obtain ⟨m, hm⟩ : ∃ m, kRem 1 = m + 1 := ⟨kRem 1 - 1, by omega⟩; rw [hm, Nat.add_sub_cancel, Nat.succ_mul]; omega
      · omega
    dsimp only [perK, k] at hKSum ⊢; omega

theorem kiClose_hubCtx_mk {r_A w slotWords T abortPC subBasePC numCallers : ℕ}
    {mode : CapMode} (hMode : mode ≠ .uncapped)
    {p : RAMProgram (linkRegs rChain r_A)} {mkRets : ℕ → List ℕ}
    (G_geom : BankGeom w slotWords) (hRetLen : (mkRets subBasePC).length = numCallers)
    (hSubCallFit : Fits w numCallers)
    (hPD0 : ProgAt p 8 (queryDispatchCode w (2 ^ w - 1) mode regALen regOutLen abortPC 8))
    (hPHub : ProgAt p (8 + queryDispatchLen mode)
      (primHubTailCode hrChain (hubBuf1Addr w) (hubBuf2Addr w) 8 (8 + queryDispatchLen mode)
        (mkRets subBasePC) abortPC)) :
    HubCtx hrChain w T abortPC 8 mode (hubBuf1Addr w) (hubBuf2Addr w)
      (bankSz w) (mkRets subBasePC ++ []) abortPC p := by
  have hw64 := G_geom.hw_lo; have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  rw [List.append_nil]
  refine ⟨by omega, hMode, hPD0, by convert hPHub using 1, hB4, by unfold hubBuf1Addr hubBuf2Addr; omega,
    by unfold Fits hubBuf1Addr; omega, by unfold Fits hubBuf2Addr; omega,
    ki_fits_of_lt_64 hw64 (by decide), by rw [hRetLen]; exact hSubCallFit⟩

/-! ## §3. Shared Stage Execution Gadgets -/

theorem kiClose_fuel0_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime entryPC doneDefaultPC loadPC : ℕ} (j : Fin 8)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hPHFuel : ProgAt p entryPC [.branch (.eq regKiFuel regZero) doneDefaultPC,
      .bin .sub regKiFuel regKiFuel regOne])
    (hPDDef : ProgAt p doneDefaultPC [.const (sBit j) 0])
    (hPcEq : doneDefaultPC + 1 = loadPC)
    (c : RAMCfg (linkRegs rChain r_A)) (hG : GlobalStateInv w c) (hpc : c.pc = entryPC)
    (hFl : c.data.regs regKiFuel = 0) (hT : c.time + 2 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = loadPC ∧ c'.data.regs (sBit j) = 0 ∧
      c'.data.mem = c.data.mem ∧ c'.time = c.time + 2 ∧
      (∀ rg, rg ≠ sBit j → c'.data.regs rg = c.data.regs rg) := by
  have hpF0 := hPHFuel 0 (by simp); simp only [Nat.add_zero] at hpF0
  have hpD0 := hPDDef 0 (by simp); simp only [Nat.add_zero] at hpD0
  let c1 : RAMCfg (linkRegs rChain r_A) := ⟨doneDefaultPC, c.data, c.time + 1, c.queries, c.touched⟩
  let c2 : RAMCfg (linkRegs rChain r_A) := ⟨loadPC, c1.data.set (sBit j) 0, c.time + 2, c.queries, c.touched⟩
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa [c1] using exec_branch_eq_true (spec := spec) (w := w) (maxTime := maxTime)
      c (by rw [hpc]; exact hpF0) (by rw [hFl, hG.hZero]) (by omega)
  have hs2 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 := by
    simpa [c2, c1, hPcEq] using exec_const (spec := spec) (w := w) (maxTime := maxTime)
      c1 hpD0 (by unfold Fits; exact Nat.two_pow_pos w) (by dsimp [c1]; omega)
  have hFr : ∀ rg, rg ≠ sBit j → c2.data.regs rg = c.data.regs rg :=
    fun rg h => by simp [c2, c1, RAMData.set, Function.update_of_ne h]
  have hG2 : GlobalStateInv w c2 := mkGInv_frame_caps (W := [sBit j]) hG
    (fun rg h => hFr rg (by simpa using h)) (reg_not_mem_of_val (by kic_reg_val))
    (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
    (fun cls => reg_not_mem_of_val (by kic_reg_val)) hG.hMemFits hG.hTouched
  exact ⟨c2, hs1.trans hs2, hG2, rfl, by simp [c2, RAMData.set], rfl, rfl, hFr⟩

theorem kiClose_handlePrefix_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {r_A w slotWords maxTime entryPC doneDefaultPC abortPC handlePC n qFuel : ℕ}
    {counts : Fin 2 → ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hPHFuel : ProgAt p entryPC [.branch (.eq regKiFuel regZero) doneDefaultPC,
      .bin .sub regKiFuel regKiFuel regOne])
    (hPHKind : ProgAt p (entryPC + 2) (kiKindGuardCode (upGQSlot w slotWords j.val) abortPC (entryPC + 2)))
    (hPHLoadGQ : ProgAt p (entryPC + 13) (loadGQWordsAtStageBankCode w j (entryPC + 13)))
    (hPHSet : ProgAt p (entryPC + 52) [.const regBank (stageBank w j), .const regKiSavePh 1])
    (hPcH : entryPC + 54 = handlePC)
    (hSlotN : wordsFor w n ≤ slotWords) (hFitN : Fits w n) (hFitQF : Fits w qFuel)
    (hFitC0 : Fits w (counts 0)) (hFitC1 : Fits w (counts 1))
    {kq : KeyIndQuery S} (hKqFit : (BitCodec.encode kq).length ≤ n)
    {fuel' : ℕ} {kRem : Fin 2 → ℕ}
    (hFlLe : fuel' + 1 ≤ qFuel) (hR0Le : kRem 0 ≤ counts 0) (hR1Le : kRem 1 ≤ counts 1)
    (c : RAMCfg (linkRegs rChain r_A)) (hG : GlobalStateInv w c) (hpc : c.pc = entryPC)
    (hFl : c.data.regs regKiFuel = fuel' + 1)
    (hR0 : c.data.regs regKiRem0 = kRem 0) (hR1 : c.data.regs regKiRem1 = kRem 1)
    (hOP : c.data.regs regOutPtr = upGQSlot w slotWords j.val)
    (hOL : c.data.regs regOutLen = (BitCodec.encode kq).length)
    (hUnp : unpackWords w c.data.mem (upGQSlot w slotWords j.val) (BitCodec.encode kq).length = BitCodec.encode kq)
    (hT0 : c.time + 11 ≤ maxTime)
    (hT1 : kRem (keyIndQueryKind kq) ≠ 0 → c.time + ((BitCodec.encode kq).length + 21 * w + 28) ≤ maxTime) :
    let k := keyIndQueryKind kq
    let kRem' := Function.update kRem k (kRem k - 1)
    if kRem k = 0 then
      ∃ c_ab : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
        GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.time ≤ c.time + 9 ∧
        (∀ rg, rg ∉ ([regKiFuel, regTmp1, regTmp2] : List _) → c_ab.data.regs rg = c.data.regs rg)
    else
      ∃ c_h : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_h ∧
        GlobalStateInv w c_h ∧ c_h.pc = handlePC ∧
        c_h.time ≤ c.time + ((BitCodec.encode kq).length + 21 * w + 28) ∧
        c_h.data.regs regBank = stageBank w j ∧ c_h.data.regs regKiSavePh = 1 ∧
        c_h.data.regs regKiFuel = fuel' ∧
        c_h.data.regs regKiRem0 = kRem' 0 ∧ c_h.data.regs regKiRem1 = kRem' 1 ∧
        (∀ u < bankSz w, c_h.data.mem (stageBank w j + u) =
          writeWords (fun m => c.data.mem (stageBank w j + m)) 0
            ((BitCodec.encode kq).length :: packBits w (BitCodec.encode kq)) u) ∧
        (∀ a, (a < stageBank w j ∨ stageBank w j + bankSz w ≤ a) → c_h.data.mem a = c.data.mem a) ∧
        (∀ rg, rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
          regTmp3, regKiFuel, regKiRem0, regKiRem1, regKiSavePh] : List _) →
          c_h.data.regs rg = c.data.regs rg) := by
  intro k kRem'
  have hw64 := G_geom.hw_lo; have hPow := G_geom.pow_eq; have hj8 := j.isLt
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  have hpF0 := hPHFuel 0 (by simp); simp only [Nat.add_zero] at hpF0
  have hpF1 := hPHFuel 1 (by simp)
  let c1 : RAMCfg (linkRegs rChain r_A) := ⟨entryPC + 1, c.data, c.time + 1, c.queries, c.touched⟩
  let c2 : RAMCfg (linkRegs rChain r_A) := ⟨entryPC + 2, c1.data.set regKiFuel fuel', c.time + 2, c.queries, c.touched⟩
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa [c1, hpc] using exec_branch_eq_false (spec := spec) (w := w) (maxTime := maxTime)
      c (by rw [hpc]; exact hpF0) (by rw [hFl, hG.hZero]; omega) (by omega)
  have hs2 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 := by
    simpa [c2, c1, show c.time + 1 + 1 = c.time + 2 by omega] using
      exec_bin (spec := spec) (w := w) (maxTime := maxTime) (v := fuel') c1 hpF1
        (by simp [c1, RAMBinOp.eval, hFl, hG.hOne]) (by unfold Fits at hFitQF ⊢; omega) (by dsimp [c1]; omega)
  have hFr2 : ∀ rg, rg ≠ regKiFuel → c2.data.regs rg = c.data.regs rg :=
    fun rg h => by simp [c2, c1, RAMData.set, Function.update_of_ne h]
  have hGQBound : upGQSlot w slotWords j.val < 15 * bankSz w := by
    have hMul : (4 + 3 * j.val) * slotWords ≤ 32 * slotWords := Nat.mul_le_mul_right slotWords (by omega)
    have hStep : (3 + 3 * j.val) * slotWords + slotWords = (4 + 3 * j.val) * slotWords := by ring
    have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; unfold upGQSlot slotBase; omega
  have hR0_2 : c2.data.regs regKiRem0 = kRem 0 := (hFr2 regKiRem0 (reg_ne_of_val (by kic_reg_val))).trans hR0
  have hR1_2 : c2.data.regs regKiRem1 = kRem 1 := (hFr2 regKiRem1 (reg_ne_of_val (by kic_reg_val))).trans hR1
  have hKG := kiKindGuardCode_exec (spec := spec) (maxTime := maxTime) (kq := kq) hw64
    (by unfold Fits; omega) hPHKind c2 rfl
    ((hFr2 regZero (reg_ne_of_val (by kic_reg_val))).trans hG.hZero)
    ((hFr2 regOne (reg_ne_of_val (by kic_reg_val))).trans hG.hOne)
    (hG.hMemFits _) hUnp (by rw [hR0_2]; unfold Fits at hFitC0 ⊢; omega)
    (by rw [hR1_2]; unfold Fits at hFitC1 ⊢; omega) (by dsimp [c2]; omega)
  have hRCurEq : (if keyIndQueryKind kq = 0 then c2.data.regs regKiRem0 else c2.data.regs regKiRem1) = kRem k := by
    dsimp only [k]; rcases hk : keyIndQueryKind kq with ⟨_ | ⟨_ | _⟩, hkLt⟩ <;> [simp [hR0_2]; simp [hR1_2]; omega]
  dsimp only at hKG; rw [hRCurEq] at hKG
  split_ifs with hKZ
  · simp only [hKZ, ↓reduceIte] at hKG
    obtain ⟨c_ab, hsAb, hpcAb, hMemAb, _, hTcAb, htAb, hFrAb⟩ := hKG
    have hFrAll : ∀ rg, rg ∉ ([regKiFuel, regTmp1, regTmp2] : List _) → c_ab.data.regs rg = c.data.regs rg :=
      fun rg hrg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
        exact (hFrAb rg (by simp [hrg])).trans (hFr2 rg hrg.1)
    have hGAb : GlobalStateInv w c_ab := mkGInv_frame_caps hG hFrAll
      (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
      (reg_not_mem_of_val (by kic_reg_val)) (fun cls => reg_not_mem_of_val (by kic_reg_val))
      (fun a => by rw [hMemAb]; exact hG.hMemFits a)
      (fun a ha => (Finset.mem_insert.1 (hTcAb ha)).elim (fun h => h ▸ hGQBound) (hG.hTouched a))
    exact ⟨c_ab, (hs1.trans hs2).trans hsAb, hGAb, hpcAb, by dsimp [c2] at htAb; omega, hFrAll⟩
  · simp only [hKZ, ↓reduceIte] at hKG; have hT := hT1 hKZ
    obtain ⟨c_kg, hsKG, hpcKG, hMemKG, _, hTcKG, htKG, hR0KG, hR1KG, hFrKG⟩ := hKG
    have hGKG : GlobalStateInv w c_kg := mkGInv_frame_caps (W := [regKiFuel, regTmp1, regTmp2, regKiRem0, regKiRem1]) hG
      (fun rg hrg => by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg; exact (hFrKG rg (by simp [hrg])).trans (hFr2 rg hrg.1))
      (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
      (reg_not_mem_of_val (by kic_reg_val)) (fun cls => reg_not_mem_of_val (by kic_reg_val))
      (fun a => by rw [hMemKG]; exact hG.hMemFits a)
      (fun a ha => (Finset.mem_insert.1 (hTcKG ha)).elim (fun h => h ▸ hGQBound) (hG.hTouched a))
    obtain ⟨c_lg, hsLG, hGLG, hpcLG, hMemLG, hMemOutLG, _, htLG, hFrLG⟩ :=
      loadGQWordsAtStageBankCode_exec (spec := spec) (maxTime := maxTime) j (BitCodec.encode kq)
        G_geom hPHLoadGQ c_kg hpcKG hGKG
        ((hFrKG regOutPtr (reg_not_mem_of_val (by kic_reg_val))).trans ((hFr2 regOutPtr (reg_ne_of_val (by kic_reg_val))).trans hOP))
        ((hFrKG regOutLen (reg_not_mem_of_val (by kic_reg_val))).trans ((hFr2 regOutLen (reg_ne_of_val (by kic_reg_val))).trans hOL))
        (by rw [hMemKG]; exact hUnp) (by unfold Fits at hFitN ⊢; omega)
        (le_trans (wordsFor_mono w hKqFit) hSlotN) (by dsimp [c2] at htKG; omega)
    have hpS0 := hPHSet 0 (by simp); simp only [Nat.add_zero] at hpS0; have hpS1 := hPHSet 1 (by simp)
    let c_h1 : RAMCfg (linkRegs rChain r_A) :=
      ⟨entryPC + 53, c_lg.data.set regBank (stageBank w j), c_lg.time + 1, c_lg.queries, c_lg.touched⟩
    let c_h : RAMCfg (linkRegs rChain r_A) :=
      ⟨handlePC, c_h1.data.set regKiSavePh 1, c_lg.time + 2, c_lg.queries, c_lg.touched⟩
    have hsH1 : ramExec (spec := spec) w p maxTime c_lg = ramExec (spec := spec) w p maxTime c_h1 := by
      simpa [c_h1, hpcLG] using exec_const (spec := spec) (w := w) (maxTime := maxTime)
        c_lg (by rw [hpcLG]; exact hpS0) (by unfold Fits; omega) (by dsimp [c2] at htKG htLG; omega)
    have hsH2 : ramExec (spec := spec) w p maxTime c_h1 = ramExec (spec := spec) w p maxTime c_h := by
      simpa [c_h, c_h1, show entryPC + 53 + 1 = handlePC by omega] using
        exec_const (spec := spec) (w := w) (maxTime := maxTime) c_h1 hpS1
          (ki_fits_of_lt_64 hw64 (by decide)) (by dsimp [c_h1, c2] at htKG htLG ⊢; omega)
    have hFrH : ∀ rg, rg ∉ ([regAPtr, regALen, regBank, regSrcB, regOutLen, regCur, regTmp1, regTmp2,
        regTmp3, regKiFuel, regKiRem0, regKiRem1, regKiSavePh] : List _) →
        c_h.data.regs rg = c.data.regs rg := fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp only [c_h, c_h1, RAMData.set, Function.update_of_ne hrg.2.2.2.2.2.2.2.2.2.2.2.2,
        Function.update_of_ne hrg.2.2.1]
      rw [hFrLG rg (by simp [hrg]), hFrKG rg (by simp [hrg])]; exact hFr2 rg hrg.2.2.2.2.2.2.2.2.2.1
    have hGH : GlobalStateInv w c_h := mkGInv_frame_caps hG hFrH
      (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
      (reg_not_mem_of_val (by kic_reg_val)) (fun cls => reg_not_mem_of_val (by kic_reg_val))
      hGLG.hMemFits hGLG.hTouched
    refine ⟨c_h, ((((hs1.trans hs2).trans hsKG).trans hsLG).trans hsH1).trans hsH2, hGH, rfl,
      by dsimp [c_h, c2] at htKG htLG ⊢; omega,
      by simp [c_h, c_h1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regBank : Fin _) ≠ regKiSavePh)],
      by simp [c_h, RAMData.set], ?_, ?_, ?_, ?_, ?_, hFrH⟩
    · simp only [c_h, c_h1, RAMData.set,
        Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiFuel : Fin _) ≠ regKiSavePh),
        Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiFuel : Fin _) ≠ regBank)]
      rw [hFrLG regKiFuel (reg_not_mem_of_val (by kic_reg_val)), hFrKG regKiFuel (reg_not_mem_of_val (by kic_reg_val))]
      simp [c2, RAMData.set]
    · simp only [c_h, c_h1, RAMData.set,
        Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiRem0 : Fin _) ≠ regKiSavePh),
        Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiRem0 : Fin _) ≠ regBank)]
      rw [hFrLG regKiRem0 (reg_not_mem_of_val (by kic_reg_val)), hR0KG, hR0_2]
      dsimp only [kRem', k]; rcases hk : keyIndQueryKind kq with ⟨_ | ⟨_ | _⟩, hkLt⟩ <;> [simp [Function.update]; simp [Function.update]; omega]
    · simp only [c_h, c_h1, RAMData.set,
        Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiRem1 : Fin _) ≠ regKiSavePh),
        Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regKiRem1 : Fin _) ≠ regBank)]
      rw [hFrLG regKiRem1 (reg_not_mem_of_val (by kic_reg_val)), hR1KG, hR1_2]
      dsimp only [kRem', k]; rcases hk : keyIndQueryKind kq with ⟨_ | ⟨_ | _⟩, hkLt⟩ <;> [simp [Function.update]; simp [Function.update]; omega]
    · intro u hu; change c_lg.data.mem (stageBank w j + u) = _; rw [hMemLG u hu]; congr 1; funext m; rw [hMemKG]; rfl
    · intro a ha; change c_lg.data.mem a = c.data.mem a; rw [hMemOutLG a ha, hMemKG]; rfl

theorem kiClose_doneExit_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime doneEntryPC loadPC : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hPDE1 : ProgAt p doneEntryPC (extractBoolBitCode (sBit j) doneEntryPC))
    (hPDE2 : ProgAt p (doneEntryPC + 5) [.jump loadPC])
    {b : Bool} (c : RAMCfg (linkRegs rChain r_A)) (hG : GlobalStateInv w c)
    (hpc : c.pc = doneEntryPC)
    (hIcoAP : ∀ a ∈ Finset.Ico (c.data.regs regAPtr) (c.data.regs regAPtr + wordsFor w (c.data.regs regALen)),
      a < (4 + j.val) * bankSz w)
    (hDecB : decodeOrDefault false (unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen)) = b)
    (hT : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = loadPC ∧ c'.data.regs (sBit j) = (if b then 1 else 0) ∧
      c'.data.mem = c.data.mem ∧ c'.time ≤ c.time + 6 ∧
      (∀ rg, rg ≠ sBit j → c'.data.regs rg = c.data.regs rg) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  have hj8 := j.isLt
  obtain ⟨c_de, hsDE, hpcDE, hBitDE, hFrDE, hMemDE, _, hTcEq0, hTcDE, htDE⟩ :=
    extractBoolBitCode_exec (spec := spec) (w := w) (maxTime := maxTime)
      (regBit := sBit j) (by omega)
      (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))
      (reg_ne_of_val (by kic_reg_val)) (reg_ne_of_val (by kic_reg_val))
      hPDE1 c hpc hG.hZero hG.hOne (by omega)
  have hpJ := hPDE2 0 (by simp); simp only [Nat.add_zero] at hpJ
  let c' : RAMCfg (linkRegs rChain r_A) := ⟨loadPC, c_de.data, c_de.time + 1, c_de.queries, c_de.touched⟩
  have hsJ : ramExec (spec := spec) w p maxTime c_de = ramExec (spec := spec) w p maxTime c' := by
    simpa [c'] using exec_jump (spec := spec) (w := w) (maxTime := maxTime) c_de (by rw [hpcDE]; exact hpJ) (by omega)
  have hG' : GlobalStateInv w c' := mkGInv_frame_caps (W := [sBit j]) hG
    (fun rg h => hFrDE rg (by simpa using h)) (reg_not_mem_of_val (by kic_reg_val))
    (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
    (fun cls => reg_not_mem_of_val (by kic_reg_val))
    (fun a => by change c_de.data.mem a < _; rw [hMemDE]; exact hG.hMemFits a)
    (fun a ha => by
      by_cases hAL0 : c.data.regs regALen = 0
      · exact hG.hTouched a (by rwa [← hTcEq0 hAL0])
      · rcases Finset.mem_insert.1 (hTcDE ha) with rfl | h1
        · have hWPos := wordsFor_pos_of_pos hw0 (by omega : 1 ≤ c.data.regs regALen)
          have hLt := hIcoAP (c.data.regs regAPtr) (Finset.mem_Ico.2 ⟨le_refl _, by omega⟩)
          have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 15 by omega); omega
        · exact hG.hTouched a h1)
  exact ⟨c', hsDE.trans hsJ, hG', rfl, by rw [← hDecB]; exact hBitDE, hMemDE, by dsimp [c']; omega, hFrDE⟩

theorem kiClose_checkLenJump_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w maxTime exitPC abortPC retPC n len : ℕ}
    {p : RAMProgram (linkRegs rChain r_A)}
    (hP : ProgAt p exitPC [.const regTmp1 n, .branch (.lt regTmp1 regALen) abortPC, .jump retPC])
    (hFitN : Fits w n) (c : RAMCfg (linkRegs rChain r_A)) (hG : GlobalStateInv w c)
    (hpc : c.pc = exitPC) (hAL : c.data.regs regALen = len) (hT : c.time + 3 ≤ maxTime) :
    if len ≤ n then
      ∃ cRet : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime cRet ∧
        GlobalStateInv w cRet ∧ cRet.pc = retPC ∧ cRet.data.mem = c.data.mem ∧
        cRet.time = c.time + 3 ∧ (∀ rg, rg ≠ regTmp1 → cRet.data.regs rg = c.data.regs rg)
    else
      ∃ c_ab : RAMCfg (linkRegs rChain r_A),
        ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c_ab ∧
        GlobalStateInv w c_ab ∧ c_ab.pc = abortPC ∧ c_ab.data.mem = c.data.mem ∧
        c_ab.time = c.time + 2 ∧ (∀ rg, rg ≠ regTmp1 → c_ab.data.regs rg = c.data.regs rg) := by
  have hp0 := hP 0 (by simp); simp only [Nat.add_zero] at hp0
  have hp1 := hP 1 (by simp); have hp2 := hP 2 (by simp)
  let c1 : RAMCfg (linkRegs rChain r_A) := ⟨exitPC + 1, c.data.set regTmp1 n, c.time + 1, c.queries, c.touched⟩
  have hs1 : ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c1 := by
    simpa [c1, hpc] using exec_const (spec := spec) (w := w) (maxTime := maxTime) c (by rw [hpc]; exact hp0) hFitN (by omega)
  have hFr1 : ∀ rg, rg ≠ regTmp1 → c1.data.regs rg = c.data.regs rg :=
    fun rg h => by simp [c1, RAMData.set, Function.update_of_ne h]
  have hG1 : GlobalStateInv w c1 := mkGInv_frame_caps (W := [regTmp1]) hG
    (fun rg h => hFr1 rg (by simpa using h)) (reg_not_mem_of_val (by kic_reg_val))
    (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
    (fun cls => reg_not_mem_of_val (by kic_reg_val)) hG.hMemFits hG.hTouched
  split_ifs with hLen
  · let c2 : RAMCfg (linkRegs rChain r_A) := ⟨exitPC + 2, c1.data, c.time + 2, c.queries, c.touched⟩
    let c3 : RAMCfg (linkRegs rChain r_A) := ⟨retPC, c2.data, c.time + 3, c.queries, c.touched⟩
    have hs2 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 := by
      simpa [c2, c1] using exec_branch_lt_false (spec := spec) (w := w) (maxTime := maxTime)
        c1 hp1 (by simp [c1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regALen : Fin _) ≠ regTmp1), hAL]; omega)
        (by dsimp [c1]; omega)
    have hs3 : ramExec (spec := spec) w p maxTime c2 = ramExec (spec := spec) w p maxTime c3 := by
      simpa [c3, c2] using exec_jump (spec := spec) (w := w) (maxTime := maxTime) c2 hp2 (by dsimp [c2]; omega)
    exact ⟨c3, (hs1.trans hs2).trans hs3, ⟨hG1.hZero, hG1.hOne, hG1.hW, hG1.hMemFits, hG1.hTouched, hG1.hCapsFit⟩, rfl, rfl, rfl, hFr1⟩
  · let c_ab : RAMCfg (linkRegs rChain r_A) := ⟨abortPC, c1.data, c.time + 2, c.queries, c.touched⟩
    have hsAb : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c_ab := by
      simpa [c_ab, c1] using exec_branch_lt_true (spec := spec) (w := w) (maxTime := maxTime)
        c1 hp1 (by simp [c1, RAMData.set, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regALen : Fin _) ≠ regTmp1), hAL]; omega)
        (by dsimp [c1]; omega)
    exact ⟨c_ab, hs1.trans hsAb, ⟨hG1.hZero, hG1.hOne, hG1.hW, hG1.hMemFits, hG1.hTouched, hG1.hCapsFit⟩, rfl, rfl, rfl, hFr1⟩

/-- Execute `loadBoolForStageCode` + `[.const regBank (stageBank w j), .const regKiSavePh 2]`. -/
theorem kiClose_loadBoolAndSetPh2_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A r₀ w slotWords maxTime loadPC nextPC : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)}
    (hPL1 : ProgAt p loadPC (loadBoolForStageCode w j))
    (hPL2 : ProgAt p (loadPC + 4) [.const regBank (stageBank w j), .const regKiSavePh 2])
    (hNext : loadPC + 6 = nextPC) (snap : RAMSnapshot r₀) (b : Bool)
    (c : RAMCfg (linkRegs rChain r_A)) (hpc : c.pc = loadPC) (hG : GlobalStateInv w c)
    (hBit : c.data.regs (sBit j) = if b then 1 else 0)
    (hMem : ∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
    (hT : c.time + 6 ≤ maxTime) :
    ∃ c' : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = nextPC ∧
      c'.data.regs regBank = stageBank w j ∧ c'.data.regs regKiSavePh = 2 ∧
      (∀ u < bankSz w, c'.data.mem (stageBank w j + u) =
        writeWords snap.data.mem 0 ([b].length :: packBits w [b]) u) ∧
      c'.time ≤ c.time + 6 ∧
      (∀ rg, rg ∉ ([regBank, regTmp1, regKiSavePh] : List _) → c'.data.regs rg = c.data.regs rg) := by
  have hw64 := G_geom.hw_lo; have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  obtain ⟨c1, hs1, hG1, hpc1, hMem1, _, _, ht1, hFr1⟩ :=
    loadBoolForStageCode_exec (spec := spec) (maxTime := maxTime) j G_geom hPL1 snap b c hpc hG hBit hMem (by omega)
  have hpS0 := hPL2 0 (by simp); simp only [Nat.add_zero] at hpS0; have hpS1 := hPL2 1 (by simp)
  let c2 : RAMCfg (linkRegs rChain r_A) :=
    ⟨loadPC + 5, c1.data.set regBank (stageBank w j), c1.time + 1, c1.queries, c1.touched⟩
  let c3 : RAMCfg (linkRegs rChain r_A) :=
    ⟨nextPC, c2.data.set regKiSavePh 2, c1.time + 2, c1.queries, c1.touched⟩
  have hs2 : ramExec (spec := spec) w p maxTime c1 = ramExec (spec := spec) w p maxTime c2 := by
    simpa [c2, hpc1] using exec_const (spec := spec) (w := w) (maxTime := maxTime)
      c1 (by rw [hpc1]; exact hpS0) (by unfold Fits; omega) (by omega)
  have hs3 : ramExec (spec := spec) w p maxTime c2 = ramExec (spec := spec) w p maxTime c3 := by
    simpa [c3, c2, show loadPC + 5 + 1 = nextPC by omega] using
      exec_const (spec := spec) (w := w) (maxTime := maxTime) c2 hpS1
        (ki_fits_of_lt_64 hw64 (by decide)) (by dsimp [c2]; omega)
  have hFr3 : ∀ rg, rg ∉ ([regBank, regTmp1, regKiSavePh] : List _) → c3.data.regs rg = c.data.regs rg :=
    fun rg hrg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
      simp [c3, c2, RAMData.set, Function.update_of_ne hrg.2.2, Function.update_of_ne hrg.1, hFr1 rg hrg.1 hrg.2.1]
  have hG3 : GlobalStateInv w c3 := mkGInv_frame_caps hG hFr3
    (reg_not_mem_of_val (by kic_reg_val)) (reg_not_mem_of_val (by kic_reg_val))
    (reg_not_mem_of_val (by kic_reg_val)) (fun cls => reg_not_mem_of_val (by kic_reg_val))
    hG1.hMemFits hG1.hTouched
  exact ⟨c3, (hs1.trans hs2).trans hs3, hG3, rfl,
    by simp [c3, c2, RAMData.set, Function.update_of_ne (reg_ne_of_val (by kic_reg_val) : (regBank : Fin _) ≠ regKiSavePh)],
    by simp [c3, RAMData.set], hMem1, by dsimp [c3]; omega, hFr3⟩

/-- Execute a single `.halt regAPtr regALen` instruction at `c_ex` inside `stageBank w j`. -/
theorem kiClose_haltRegAPtr_exec {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_A w slotWords maxTime : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {p : RAMProgram (linkRegs rChain r_A)} {outBits : List Bool}
    {c_ex : RAMCfg (linkRegs rChain r_A)}
    (hpH : p[c_ex.pc]? = some (.halt regAPtr regALen))
    (hGEx : GlobalStateInv w c_ex)
    (hALEx : c_ex.data.regs regALen = outBits.length)
    (hAPEnd : c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w)
    (hUnpEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits)
    (hTime : c_ex.time + 1 + wordsFor w outBits.length ≤ maxTime) :
    ∃ cEnd : RAMCfg (linkRegs rChain r_A),
      ramExec (spec := spec) w p maxTime c_ex = pure (some (outBits, cEnd)) ∧
      cEnd.data = c_ex.data ∧ cEnd.time ≤ maxTime ∧
      (∀ a ∈ cEnd.touched, a < 15 * bankSz w) := by
  have hPow := G_geom.pow_eq; have hB4 := G_geom.bank_ge_four
  obtain ⟨_, hStageEnd⟩ := ki_stageBank_bounds (w := w) j
  have hFitAPEnd : Fits w (c_ex.data.regs regAPtr + wordsFor w outBits.length) := by
    unfold Fits; omega
  have hHaltTime : c_ex.time + 1 + wordsFor w (c_ex.data.regs regALen) ≤ maxTime := by rw [hALEx]; exact hTime
  let cEnd : RAMCfg (linkRegs rChain r_A) :=
    { c_ex with
      time := c_ex.time + 1 + wordsFor w (c_ex.data.regs regALen)
      touched := c_ex.touched ∪ Finset.Ico (c_ex.data.regs regAPtr)
        (c_ex.data.regs regAPtr + wordsFor w (c_ex.data.regs regALen)) }
  have hStepH : ramStep (spec := spec) w RAMMacros.none p c_ex = pure (.halt outBits cEnd) := by
    unfold ramStep; rw [hpH]; simp [hALEx, hFitAPEnd, hUnpEx, cEnd]
  have hsH := ramExec_det_halt (spec := spec) (w := w) (maxTime := maxTime)
    hpH (by dsimp [ramInstrPreCost]; omega) hStepH hHaltTime
  exact ⟨cEnd, hsH, rfl, hHaltTime, fun a ha =>
    (Finset.mem_union.1 ha).elim (hGEx.hTouched a) (fun h => by rw [Finset.mem_Ico, hALEx] at h; omega)⟩

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose
