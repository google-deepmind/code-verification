/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import flatCtrl, flatSlot, fAAdv, embFlatR1, embFlatR2, fc* appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets -- proof-setup: allow-public-import flatAdvQBridgeCode, flatAdvQRetCode appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import GlobalStateInv, BankGeom, bankSz, rChain appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import writeWords_packBits_lt used in adversary return lemmas
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import CoupPureQB appears in public signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import RAMDataFits, capReg, sysReg, linkRegs appear in public signatures
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec, liftPred appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import compileAdvUnit, advDispBasePC, advDispFuel, advQuerySitesAux appear in public signatures

/-!
# Shared Adversary-Loop Execution Engine (`AutoFlatlinkAdvLoop`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Factors the common adversary execution loop (`adv_step_classify_at` + `detStep` + `randStep` +
`haltSite` unpack + `querySite` unpack + `flatAdvQBridgeCode_exec_pos_at` + `flatAdvQRetCode_exec_at`
+ `binTreeAux_exec`) shared across `FlatSessionPrologueModel`, `FlatSessionPrologueModel2B`,
`FlatSessionPrologueCli1C`, and `FlatSessionPrologueCli2B`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep ShortAnsAt packBits ramCanonQueriesWhere ramInstrPreCost ramLoad ramRunHaltsAt
  ramStep ramStepWithin restrictAnsAt specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux binTreeAux_exec liftPred
  ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (RAMDataFits capReg capReg_ne_fA
  capReg_ne_sys fA fR fR_ne_fA linkRegs packBits_length ramDataFits_ramStep regALen regAOut regAPtr
  regCur regOne regOutLen regOutPtr regRetIdx regSrcB regStage regTmp1 regTmp2 regTmp3 regW
  regZero sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_length
  wordsFor_mono wordsFor_succ writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.BankedChainLink (writeWords_packBits_lt)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advDispBasePC advDispFuel advDispLeaves
  advQuerySitesAux adv_step_classify_at compileAdvBodyAux_length compileAdvUnit
  compileHaltStubs_length compileQueryStubsAux_length le_two_pow_advDispFuel
  ramCanonQueriesAt_at_query unpackWords_writeWords_packBits)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv bankSz rChain)
open Computational.Proofs.WordRAM.Link.BankedChainStep (CoupPureQB)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (
  embFlatR1 embFlatR1_ne_fAAdv embFlatR1_ne_flatCtrl embFlatR1_ne_sys embFlatR2 embFlatR2_ne_fAAdv
  embFlatR2_ne_flatCtrl embFlatR2_ne_sys fAAdv fAAdv_injective fcAdvSaveOut fcAdvSaveQLen
  fcAdvSaveRet flatCtrl flatCtrl_ne_fAAdv flatCtrl_ne_flatCtrl flatCtrl_ne_sys flatRShift flatSlot
  flatSlot_ge_three_bank)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueGadgets (flatAdvQBridgeCode
  flatAdvQBridgeCode_exec_pos_at flatAdvQRetCode flatAdvQRetCode_exec_at)

/-- Inductive per-kind query budget along `ramRunWithin`: whenever `p_A` makes a valid `G` query
`gq`, `0 < rem (kindOf gq)` holds and every `ansG`-short answer continues with `rem (kindOf gq) - 1`. -/
@[expose] def RAMKindBudgetAt {ιG : Type} (G : OracleSpec ιG)
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r_A K : ℕ} (w : ℕ) (p_A : RAMProgram r_A) (T_A : ℕ) (ansG : G.Domain → ℕ)
    (kindOf : G.Domain → Fin K) :
    ℕ → (Fin K → ℕ) → RAMCfg r_A → Prop
  | 0, _, _ => True
  | fuel + 1, rem, c =>
      match p_A[c.pc]? with
      | some (.query ptr len outR outLen) =>
          if c.time + 1 + wordsFor w (c.data.regs len) ≤ T_A then
            if Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) then
              match BitCodec.decode (α := G.Domain)
                  (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
              | some (gq, _) =>
                  0 < rem (kindOf gq) ∧
                  ∀ ans : G.Range gq, ShortAnsAt G ansG gq ans →
                    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
                    let ws := packBits w bits
                    let c' : RAMCfg r_A :=
                      { pc := c.pc + 1
                        data := ⟨Function.update c.data.regs outLen bits.length,
                                 writeWords c.data.mem (c.data.regs outR) ws⟩
                        time := c.time + 1 + wordsFor w (c.data.regs len) + ws.length
                        queries := c.queries + 1
                        touched := c.touched ∪
                          Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                          Finset.Ico (c.data.regs outR) (c.data.regs outR + ws.length) }
                    Fits w bits.length → Fits w (c.data.regs outR + ws.length) → c'.time ≤ T_A →
                    RAMKindBudgetAt G w p_A T_A ansG kindOf fuel
                      (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c'
              | none => True
            else True
          else True
      | _ =>
          ∀ c', RAMStep.next c' ∈ support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c) →
            RAMKindBudgetAt G w p_A T_A ansG kindOf fuel rem c'

/-! ## §1. Generic `ramStepWithin` Spec-Change & DataFits Lemmas -/

theorem pure_ne_queryBind_fl {ι : Type} {S : OracleSpec ι} {α : Type}
    (a : α) (q : S.Domain) (k : S.Range q → OracleComp S α) :
    (pure a : OracleComp S α) ≠ (liftM (OracleSpec.query (spec := S) q) >>= k) := by
  intro h
  have h0 : OracleComp.IsQueryBoundP (pure a : OracleComp S α) (fun _ => True) 0 := by simp
  rw [h, isQueryBoundP_query_bind_iff] at h0
  rcases h0.1 with hF | hGt
  · exact hF trivial
  · omega

theorem not_query_of_ramStepWithin_pure_fl {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hSW : ramStepWithin (spec := G) w RAMMacros.none T p c = pure (.next c')) :
    ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol) := by
  intro ptr len o ol hpQ
  have hTPre : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
    by_contra hNP; unfold ramStepWithin at hSW
    have : ¬ (c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ T) := by
      simp [ramInstrPreCost]; omega
    simp [hpQ, this] at hSW
  have hTPre' : c.time + ramInstrPreCost w RAMMacros.none (.query ptr len o ol) c.data.regs ≤ T := by
    simp [ramInstrPreCost]; omega
  have hFitQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
    by_contra hNF; unfold ramStepWithin ramStep at hSW; simp [hpQ, hTPre', hNF] at hSW
  rcases hD : BitCodec.decode (α := G.Domain)
      (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨gq, rem⟩
  · unfold ramStepWithin ramStep at hSW; simp [hpQ, hTPre', hFitQ, hD] at hSW
  · unfold ramStepWithin ramStep at hSW
    simp only [hpQ, hTPre', hFitQ, hD, ↓reduceIte, bind_assoc] at hSW
    exact absurd hSW.symm (pure_ne_queryBind_fl _ _ _)

theorem ramStepWithin_det_spec_change_fl {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hNoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (h : ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure (.next c')) :
    ramStepWithin (spec := S₂) w RAMMacros.none T p c = pure (.next c') := by
  unfold ramStepWithin ramStep at h ⊢
  cases hp : p[c.pc]? with
  | none => rw [hp] at h; simp at h
  | some instr =>
      rw [hp] at h
      cases instr with
      | query ptr len o ol => exact absurd hp (hNoQ ptr len o ol)
      | rand d s =>
          dsimp only [ramInstrPreCost] at h
          by_cases hPre : c.time + 1 ≤ T
          · simp only [hPre, ↓reduceIte, bind_assoc] at h
            exact absurd h.symm (pure_ne_queryBind_fl _ _ _)
          · simp only [hPre, ↓reduceIte] at h; injection h with hF; cases hF
      | «macro» id ptr len out outLen =>
          dsimp only [ramInstrPreCost] at h
          by_cases hPre : c.time + (1 + RAMMacros.none.cost id + wordsFor w (c.data.regs len)) ≤ T
          · simp only [hPre, ↓reduceIte] at h; split_ifs at h <;> simp [RAMMacros.none] at h
          · simp only [hPre, ↓reduceIte] at h; injection h with hF; cases hF
      | halt ptr len =>
          dsimp only [ramInstrPreCost] at h
          by_cases hPre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T
          · simp only [hPre, ↓reduceIte] at h
            by_cases hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · simp only [hFit, ↓reduceIte, pure_bind] at h; split_ifs at h <;> simp at h
            · simp [hFit] at h
          · simp only [hPre, ↓reduceIte] at h; injection h with hF; cases hF
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
          dsimp only [ramInstrPreCost] at h ⊢
          by_cases hPre : c.time + 1 ≤ T
          · simp only [hPre, ↓reduceIte, pure_bind] at h ⊢
            try split_ifs at h ⊢
            all_goals simp_all
          · simp only [hPre, ↓reduceIte] at h; injection h with hF; cases hF

theorem ramStepWithin_halt_spec_change_fl {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {out : List Bool} {ptr len : Fin r}
    (hp : p[c.pc]? = some (.halt ptr len))
    (h : ramStepWithin (spec := S₁) w RAMMacros.none T p c = pure (.halt out c')) :
    ramStepWithin (spec := S₂) w RAMMacros.none T p c = pure (.halt out c') := by
  unfold ramStepWithin ramStep at h ⊢
  rw [hp] at h ⊢; dsimp only [ramInstrPreCost] at h ⊢
  by_cases hPre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T
  · simp only [hPre, ↓reduceIte] at h ⊢
    by_cases hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
    · simp only [hFit, ↓reduceIte, pure_bind] at h ⊢; split_ifs at h ⊢ <;> simp_all
    · simp [hFit] at h
  · simp only [hPre, ↓reduceIte] at h; injection h with hF; cases hF

theorem ramStepWithin_rand_spec_change_fl {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec (Σ q : S₁.Domain, S₁.Range q)]
    [BitCodec S₂.Domain] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {r w T bnd : ℕ} {p : RAMProgram r} {c : RAMCfg r} {c_next : Fin (bnd + 1) → RAMCfg r}
    (hNoQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol))
    (h : ramStepWithin (spec := S₁) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + S₁) (.inl bnd) :
          OracleComp (unifSpec + S₁) (Fin (bnd + 1))) >>= fun v => pure (.next (c_next v)))) :
    ramStepWithin (spec := S₂) w RAMMacros.none T p c =
      ((OracleSpec.query (spec := unifSpec + S₂) (.inl bnd) :
          OracleComp (unifSpec + S₂) (Fin (bnd + 1))) >>= fun v => pure (.next (c_next v))) := by
  unfold ramStepWithin ramStep at h ⊢
  cases hp : p[c.pc]? with
  | none => rw [hp] at h; dsimp only at h; exact absurd h (pure_ne_queryBind_fl _ _ _)
  | some instr =>
      rw [hp] at h
      cases instr with
      | query ptr len o ol => exact absurd hp (hNoQ ptr len o ol)
      | rand d s =>
          dsimp only [ramInstrPreCost] at h ⊢
          by_cases hPre : c.time + 1 ≤ T
          · simp only [hPre, ↓reduceIte, bind_assoc] at h ⊢
            change OracleComp.queryBind (spec := unifSpec + S₁) (Sum.inl (c.data.regs s)) (fun x =>
                (pure (if Fits w x.val then
                  RAMStep.next { c with pc := c.pc + 1, data := c.data.set d x.val, time := c.time + 1 }
                else RAMStep.fault) : OracleComp (unifSpec + S₁) (RAMStep r)) >>= fun (st : RAMStep r) =>
                  match st with
                  | RAMStep.next c' => if c'.time ≤ T then pure (RAMStep.next c') else pure RAMStep.fault
                  | RAMStep.halt out c' => if c'.time ≤ T then pure (RAMStep.halt out c') else pure RAMStep.fault
                  | RAMStep.fault => pure RAMStep.fault) =
                OracleComp.queryBind (spec := unifSpec + S₁) (Sum.inl bnd) (fun v =>
                  pure (RAMStep.next (c_next v))) at h
            injection h with hQ hCont
            cases hQ
            refine bind_congr fun v => ?_
            have hv := congrFun (eq_of_heq hCont) v
            simp only [pure_bind] at hv ⊢
            by_cases hFit : Fits w v.val
            · simp only [hFit, hPre, ↓reduceIte] at hv ⊢; injection hv with hSt; rw [hSt]
            · simp only [hFit, ↓reduceIte] at hv; injection hv with hSt; cases hSt
          · simp only [hPre, ↓reduceIte] at h; exact absurd h (pure_ne_queryBind_fl _ _ _)
      | «macro» id ptr len out outLen =>
          dsimp only [ramInstrPreCost] at h
          by_cases hPre : c.time + (1 + RAMMacros.none.cost id + wordsFor w (c.data.regs len)) ≤ T
          · simp only [hPre, ↓reduceIte] at h
            split_ifs at h <;> (try simp only [RAMMacros.none, simulateQ_pure, pure_bind] at h) <;>
              exact absurd h (pure_ne_queryBind_fl _ _ _)
          · simp only [hPre, ↓reduceIte] at h; exact absurd h (pure_ne_queryBind_fl _ _ _)
      | halt ptr len =>
          dsimp only [ramInstrPreCost] at h
          by_cases hPre : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T
          · simp only [hPre, ↓reduceIte] at h
            by_cases hFit : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
            · simp only [hFit, ↓reduceIte, pure_bind] at h
              split_ifs at h <;> exact absurd h (pure_ne_queryBind_fl _ _ _)
            · simp only [hFit, ↓reduceIte, pure_bind] at h; exact absurd h (pure_ne_queryBind_fl _ _ _)
          · simp only [hPre, ↓reduceIte] at h; exact absurd h (pure_ne_queryBind_fl _ _ _)
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
          dsimp only [ramInstrPreCost] at h
          by_cases hPre : c.time + 1 ≤ T
          · simp only [hPre, ↓reduceIte, pure_bind] at h
            try split_ifs at h
            all_goals
              try dsimp only at h
              try split_ifs at h
              all_goals exact absurd h (pure_ne_queryBind_fl _ _ _)
          · simp only [hPre, ↓reduceIte] at h; exact absurd h (pure_ne_queryBind_fl _ _ _)

theorem ramDataFits_of_stepWithin_next_fl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  cases hp : p[c.pc]? with
  | none => simp [hp] at hMem
  | some instr =>
      rw [hp] at hMem; dsimp only at hMem
      split_ifs at hMem with hPre
      · rw [mem_support_bind_iff] at hMem
        obtain ⟨st, hst, hPost⟩ := hMem
        cases st with
        | fault => simp at hPost
        | halt _ _ => dsimp only at hPost; split_ifs at hPost <;> simp at hPost
        | next c₁ =>
            dsimp only at hPost; split_ifs at hPost
            · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hPost
              subst hPost; exact (ramDataFits_ramStep hFits hst).1 _ rfl
            · simp at hPost
      · simp at hMem

theorem ramDataFits_of_stepWithin_halt_fl {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {out : List Bool}
    (hFits : RAMDataFits w c.data)
    (hMem : RAMStep.halt out c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    RAMDataFits w c'.data := by
  unfold ramStepWithin at hMem
  cases hp : p[c.pc]? with
  | none => simp [hp] at hMem
  | some instr =>
      rw [hp] at hMem; dsimp only at hMem
      split_ifs at hMem with hPre
      · rw [mem_support_bind_iff] at hMem
        obtain ⟨st, hst, hPost⟩ := hMem
        cases st with
        | fault => simp at hPost
        | next _ => dsimp only at hPost; split_ifs at hPost <;> simp at hPost
        | halt o₁ c₁ =>
            dsimp only at hPost; split_ifs at hPost
            · simp only [support_pure, Set.mem_singleton_iff, RAMStep.halt.injEq] at hPost
              rcases hPost with ⟨rfl, rfl⟩; exact (ramDataFits_ramStep hFits hst).2 _ _ rfl
            · simp at hPost
      · simp at hMem

theorem mem_eq_of_rand_stepWithin_fl {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {d s : Fin r}
    (hpR : p[c.pc]? = some (.rand d s))
    (hM : RAMStep.next c' ∈ support (ramStepWithin (spec := G) w RAMMacros.none T p c)) :
    c'.data.mem = c.data.mem := by
  unfold ramStepWithin ramStep at hM
  rw [hpR] at hM; dsimp only [ramInstrPreCost] at hM
  by_cases hP : c.time + 1 ≤ T
  · simp only [hP, ↓reduceIte, bind_assoc] at hM
    rw [mem_support_bind_iff] at hM
    obtain ⟨u, _, hu⟩ := hM
    simp only [pure_bind] at hu
    by_cases hF : Fits w u.val
    · simp only [hF, hP, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hu
      rw [hu]; rfl
    · simp only [hF, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hu; cases hu
  · simp only [hP, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hM; cases hM

/-! ## §2. Adversary Register, Dispatch & `GlobalStateInv` Helpers -/

theorem advSysNodup {r_A : ℕ} :
    List.Nodup ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain (flatRShift + r_A)))) := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, and_true, ← ne_eq]
  exact ⟨⟨sysReg_ne (by decide), sysReg_ne (by decide), sysReg_ne (by decide)⟩,
    ⟨sysReg_ne (by decide), sysReg_ne (by decide)⟩, sysReg_ne (by decide)⟩

theorem fAAdv_not_mem_advSys {r_A : ℕ} (j : Fin r_A) :
    fAAdv j ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List (Fin (linkRegs rChain (flatRShift + r_A)))) := by
  simp [fAAdv, RelocTight.fAShift, (sysReg_ne_fA _ _ _).symm]

theorem fAAdv_ne_sysReg {r_A : ℕ} (j : Fin r_A) (k : ℕ) (hk : k < 22) :
    fAAdv j ≠ sysReg k hk :=
  (sysReg_ne_fA k hk _).symm

theorem fAAdv_ne_capReg {r_A : ℕ} (j : Fin r_A) (cls : Fin 4) :
    fAAdv j ≠ capReg cls :=
  (capReg_ne_fA cls _).symm

theorem progAt_advDisp_of_compileAdvUnit {r_A advBasePC advQBridgePC advHaltPC faultPC : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A)) :
    ProgAt p (advDispBasePC advBasePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length) 0
        (advDispBasePC advBasePC p_A) (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))) := by
  obtain ⟨_, hPDisp⟩ := ProgAt.split_append hProgAdv
  simpa [advDispBasePC, compileAdvBodyAux_length, compileQueryStubsAux_length,
    compileHaltStubs_length, Nat.add_assoc] using hPDisp

theorem globalStateInv_of_advDetStep {r_A w advLim : ℕ}
    {c_L c_L' : RAMCfg (linkRegs rChain (flatRShift + r_A))} {c_A' : RAMCfg r_A}
    (hAdvLim : advLim ≤ 15 * bankSz w)
    (hGL : GlobalStateInv w c_L) (hFitsA' : RAMDataFits w c_A'.data)
    (hFrL' : ∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMem0' : ∀ u < advLim, c_L'.data.mem u = c_A'.data.mem u)
    (hMemOut' : ∀ a, advLim ≤ a → c_L'.data.mem a = c_L.data.mem a)
    (htcL' : c_L'.touched ⊆ c_L.touched ∪ Finset.Ico 0 advLim) :
    GlobalStateInv w c_L' :=
  { hZero := (hFrL' regZero (fun j => (fAAdv_ne_sysReg j 0 (by decide)).symm)).trans hGL.hZero
    hOne := (hFrL' regOne (fun j => (fAAdv_ne_sysReg j 1 (by decide)).symm)).trans hGL.hOne
    hW := (hFrL' regW (fun j => (fAAdv_ne_sysReg j 2 (by decide)).symm)).trans hGL.hW
    hMemFits := fun a => by
      by_cases ha : a < advLim
      · rw [hMem0' a ha]; exact hFitsA'.2 a
      · rw [hMemOut' a (by omega)]; exact hGL.hMemFits a
    hTouched := fun a ha => by
      have h1 := htcL' ha; simp only [Finset.mem_union, Finset.mem_Ico] at h1
      rcases h1 with h0 | hB; exact hGL.hTouched a h0; omega
    hCapsFit := fun cls => by
      rw [hFrL' (capReg cls) (fun j => (fAAdv_ne_capReg j cls).symm)]; exact hGL.hCapsFit cls }

theorem globalStateInv_of_advRandStep {r_A w : ℕ}
    {c_L c_L' : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hGL : GlobalStateInv w c_L)
    (hFrV : ∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c_L'.data.regs rg = c_L.data.regs rg)
    (hMemV : c_L'.data.mem = c_L.data.mem) (htcV : c_L'.touched = c_L.touched) :
    GlobalStateInv w c_L' :=
  { hZero := (hFrV regZero (fun j => (fAAdv_ne_sysReg j 0 (by decide)).symm)).trans hGL.hZero
    hOne := (hFrV regOne (fun j => (fAAdv_ne_sysReg j 1 (by decide)).symm)).trans hGL.hOne
    hW := (hFrV regW (fun j => (fAAdv_ne_sysReg j 2 (by decide)).symm)).trans hGL.hW
    hMemFits := fun a => by rw [hMemV]; exact hGL.hMemFits a
    hTouched := fun a ha => by rw [htcV] at ha; exact hGL.hTouched a ha
    hCapsFit := fun cls => by
      rw [hFrV (capReg cls) (fun j => (fAAdv_ne_capReg j cls).symm)]; exact hGL.hCapsFit cls }

theorem globalStateInv_of_advStub {r_A w : ℕ}
    {c_L c_s : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hGL : GlobalStateInv w c_L)
    (hFr : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) → c_s.data.regs rg = c_L.data.regs rg)
    (hmem : c_s.data.mem = c_L.data.mem) (htc : c_s.touched = c_L.touched) :
    GlobalStateInv w c_s :=
  { hZero := (hFr regZero (by simp [sysReg_ne])).trans hGL.hZero
    hOne := (hFr regOne (by simp [sysReg_ne])).trans hGL.hOne
    hW := (hFr regW (by simp [sysReg_ne])).trans hGL.hW
    hMemFits := fun a => by rw [hmem]; exact hGL.hMemFits a
    hTouched := fun a ha => by rw [htc] at ha; exact hGL.hTouched a ha
    hCapsFit := fun cls => by rw [hFr (capReg cls) (by simp [capReg_ne_sys])]; exact hGL.hCapsFit cls }

theorem globalStateInv_of_data_eq {r_A w : ℕ}
    {c c' : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hG : GlobalStateInv w c) (hdata : c'.data = c.data) (htc : c'.touched = c.touched) :
    GlobalStateInv w c' :=
  { hZero := by rw [hdata]; exact hG.hZero
    hOne := by rw [hdata]; exact hG.hOne
    hW := by rw [hdata]; exact hG.hW
    hMemFits := by rw [hdata]; exact hG.hMemFits
    hTouched := by rw [htc]; exact hG.hTouched
    hCapsFit := by rw [hdata]; exact hG.hCapsFit }

theorem advHalt_aptr_lt {r_A w advLim : ℕ} {c_A : RAMCfg r_A}
    {c_h : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    {ptr len : Fin r_A} {outBits : List Bool}
    (hw0 : 0 < w) (hAdvLim : advLim ≤ 15 * bankSz w)
    (hAPH : c_h.data.regs regAPtr = c_A.data.regs ptr)
    (hOutEq : outBits = unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hIcoH : ∀ a ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
      a < advLim)
    (hPostH : ∃ y remB, BitCodec.decode (α := Bool) outBits = some (y, remB)) :
    c_h.data.regs regAPtr < 15 * bankSz w := by
  rw [hAPH]
  obtain ⟨y, remB, hDecB⟩ := hPostH
  have hLenPos : 0 < outBits.length := by cases outBits <;> simp [BitCodec.decode] at hDecB ⊢
  have hRegLenPos : 0 < c_A.data.regs len := by
    rw [hOutEq, unpackWords_length hw0] at hLenPos; exact hLenPos
  have hWPos : 0 < wordsFor w (c_A.data.regs len) := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
  have := hIcoH (c_A.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  omega

/-! ## §3. Clean `flatAdvQBridge` + `flatAdvQRet`/`binTreeAux` Packaged Steps -/

/-- Executes `flatAdvQBridgeCode_exec_pos_at` after the adversary query stub `c_q` (with `c_q.data.mem = c_L.data.mem`),
returning the loaded transducer bank memory (`c₀`), memory preservation outside `dstBank` and `flatSlot 0`,
`flatSlot 0` unpacking, and pre-composed register frames against `c_L`! -/
theorem flatAdvQBridge_exec_pos_clean {ιG ιOut : Type}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r₀ r_A w slotWords dstBank phaseVal maxTime basePC fuelZeroPC fuel advEnd fuelIdx phIdx : ℕ}
    {hFuelIdx : fuelIdx < 32} {hPhIdx : phIdx < 32}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))}
    (G_geom : BankGeom w slotWords)
    (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hFuelNeSave : fuelIdx ≠ 10 ∧ fuelIdx ≠ 11 ∧ fuelIdx ≠ 12)
    (hPhNeSave : phIdx ≠ 10 ∧ phIdx ≠ 11 ∧ phIdx ≠ 12)
    (hPhNeFuel : phIdx ≠ fuelIdx)
    (hDstBank : dstBank + bankSz w ≤ 3 * bankSz w)
    (hProgQB : ProgAt p basePC
      (flatAdvQBridgeCode w slotWords dstBank phaseVal basePC fuelZeroPC
        (flatCtrl fuelIdx hFuelIdx) (flatCtrl phIdx hPhIdx)))
    {c_A : RAMCfg r_A} {ptr len outR _outLen : Fin r_A} {k : ℕ} {gq : G.Domain}
    {snap : RAMSnapshot r₀} {c₀ : RAMCfg r₀}
    {c_L c_q : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hGQ : GlobalStateInv w c_q) (hpcQ : c_q.pc = basePC)
    (hmemQ : c_q.data.mem = c_L.data.mem)
    (hAPQ : c_q.data.regs regAPtr = c_A.data.regs ptr)
    (hALQ : c_q.data.regs regALen = c_A.data.regs len)
    (hAOQ : c_q.data.regs regAOut = c_A.data.regs outR)
    (hRTQ : c_q.data.regs regRetIdx = k)
    (hFrQ : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) →
      c_q.data.regs rg = c_L.data.regs rg)
    (hUnpLQ : unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len))
    (hUnpEqG : unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq)
    (hLenEqG : c_A.data.regs len = (BitCodec.encode gq).length)
    (hFuelL : c_L.data.regs (flatCtrl fuelIdx hFuelIdx) = fuel + 1)
    (hFitFuel : Fits w fuel) (hFitPh : Fits w phaseVal)
    (hSrcEnd : c_A.data.regs ptr + wordsFor w (c_A.data.regs len) ≤ advEnd)
    (hQLenSlot : wordsFor w (c_A.data.regs len) ≤ slotWords)
    (hQLenBank : 1 + wordsFor w (c_A.data.regs len) ≤ bankSz w)
    (hFitQLen : Fits w (c_A.data.regs len))
    (hMemSnap : ∀ u < bankSz w, c_L.data.mem (dstBank + u) = snap.data.mem u)
    (hTime : c_q.time + (42 * c_A.data.regs len + 17) ≤ maxTime) :
    ∃ c_br : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c_q = ramExec (spec := spec_out) w p maxTime c_br ∧
      GlobalStateInv w c_br ∧
      c_br.pc = basePC + 56 ∧
      c_br.data.regs (flatCtrl fuelIdx hFuelIdx) = fuel ∧
      c_br.data.regs fcAdvSaveOut = c_A.data.regs outR ∧
      c_br.data.regs fcAdvSaveRet = k ∧
      c_br.data.regs fcAdvSaveQLen = c_A.data.regs len ∧
      c_br.data.regs (flatCtrl phIdx hPhIdx) = phaseVal ∧
      c₀.data.regs = snap.data.regs ∧
      (∀ u < bankSz w, c_br.data.mem (dstBank + u) = c₀.data.mem u) ∧
      (∀ a, (a < dstBank ∨ (dstBank + bankSz w ≤ a ∧ a < flatSlot w slotWords 0) ∨
          flatSlot w slotWords 0 + slotWords ≤ a) → c_br.data.mem a = c_L.data.mem a) ∧
      unpackWords w c_br.data.mem (flatSlot w slotWords 0) (c_A.data.regs len) = BitCodec.encode gq ∧
      c_br.queries = c_q.queries ∧
      c_br.time ≤ c_q.time + (42 * c_A.data.regs len + 17) ∧
      (∀ ci (hci : ci < 32), ci ≠ fuelIdx → ci ≠ phIdx → ci ≠ 10 → ci ≠ 11 → ci ≠ 12 →
        c_br.data.regs (flatCtrl ci hci) = c_L.data.regs (flatCtrl ci hci)) ∧
      (∀ cls, c_br.data.regs (capReg cls) = c_L.data.regs (capReg cls)) ∧
      (∀ {r₁ : ℕ} (hr₁ : r₁ ≤ 256) (i : Fin r₁),
        c_br.data.regs (embFlatR1 hr₁ i) = c_L.data.regs (embFlatR1 hr₁ i)) ∧
      (∀ {r₂ : ℕ} (hr₂ : r₂ ≤ 256) (i : Fin r₂),
        c_br.data.regs (embFlatR2 hr₂ i) = c_L.data.regs (embFlatR2 hr₂ i)) ∧
      (∀ j : Fin r_A, c_br.data.regs (fAAdv j) = c_L.data.regs (fAAdv j)) ∧
      (∀ i : Fin rChain, c_br.data.regs (fR i) = c_L.data.regs (fR i)) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  obtain ⟨c_br, eBr, hGBr, hpcBr, hFuelBr, hSOBr, hSRBr, hSLBr, hPhBr, hmemBr, hqBr, htBr, hFrBr⟩ :=
    flatAdvQBridgeCode_exec_pos_at (spec := spec_out) (maxTime := maxTime) (fuel := fuel)
      G_geom hAdvEnd (flatCtrl_ne_sys fuelIdx hFuelIdx)
      ⟨flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeSave.1,
       flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeSave.2.1,
       flatCtrl_ne_flatCtrl hFuelIdx (by decide) hFuelNeSave.2.2⟩
      (flatCtrl_ne_sys phIdx hPhIdx)
      ⟨flatCtrl_ne_flatCtrl hPhIdx (by decide) hPhNeSave.1,
       flatCtrl_ne_flatCtrl hPhIdx (by decide) hPhNeSave.2.1,
       flatCtrl_ne_flatCtrl hPhIdx (by decide) hPhNeSave.2.2⟩
      (flatCtrl_ne_flatCtrl hPhIdx hFuelIdx hPhNeFuel)
      hDstBank hProgQB c_q hGQ hpcQ
      ((hFrQ (flatCtrl fuelIdx hFuelIdx) (by simp [flatCtrl_ne_sys])).trans hFuelL)
      hFitFuel hFitPh
      (by rw [hAPQ, hALQ]; exact hSrcEnd)
      (by rw [hALQ]; exact hQLenSlot)
      (by rw [hALQ]; exact hQLenBank)
      (by rw [hALQ]; exact hFitQLen)
      (by rw [hALQ]; exact hTime)
  have hQBitsEq : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
      BitCodec.encode gq := by rw [hmemQ, hAPQ, hALQ, hUnpLQ]; exact hUnpEqG
  rw [hQBitsEq] at hmemBr
  have hRegsC0 : c₀.data.regs = snap.data.regs := by
    simp only [ramLoad] at hLoad; split_ifs at hLoad; injection hLoad with hEq; subst hEq; rfl
  have hMemC0 : c₀.data.mem = writeWords snap.data.mem 0
      ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)) := by
    simp only [ramLoad] at hLoad; split_ifs at hLoad; injection hLoad with hEq; subst hEq; rfl
  have hLenB : 1 + wordsFor w (BitCodec.encode gq).length ≤ bankSz w := by rw [← hLenEqG]; exact hQLenBank
  have hLenS : wordsFor w (BitCodec.encode gq).length ≤ slotWords := by rw [← hLenEqG]; exact hQLenSlot
  refine ⟨c_br, eBr, hGBr, hpcBr, hFuelBr, hSOBr.trans hAOQ, hSRBr.trans hRTQ, hSLBr.trans hALQ, hPhBr,
    hRegsC0, ?_, ?_, ?_, hqBr, by rw [hALQ] at htBr; exact htBr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [hmemBr, hMemC0]
    let ws0 := (BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)
    by_cases hIn : u < ws0.length
    · rw [writeWords_in _ dstBank ws0 u hIn]
      conv_rhs => rw [show u = 0 + u from (Nat.zero_add u).symm]
      rw [writeWords_in _ 0 ws0 u hIn]
    · rw [writeWords_out _ dstBank ws0 (dstBank + u) (Or.inr (by omega)),
        writeWords_out _ (flatSlot w slotWords 0) _ (dstBank + u)
          (Or.inl (by have := flatSlot_ge_three_bank w slotWords 0; omega)),
        hmemQ, hMemSnap u hu, writeWords_out _ 0 ws0 u (Or.inr (by omega))]
  · intro a ha
    rw [hmemBr]
    have hNotDst : a < dstBank ∨ dstBank + (1 + wordsFor w (BitCodec.encode gq).length) ≤ a := by
      rcases ha with h1 | ⟨h1, _⟩ | h1
      · left; exact h1
      · right; omega
      · right; have := flatSlot_ge_three_bank w slotWords 0; omega
    have hNotS0 : a < flatSlot w slotWords 0 ∨ flatSlot w slotWords 0 + wordsFor w (BitCodec.encode gq).length ≤ a := by
      rcases ha with h1 | ⟨_, h2⟩ | h1
      · left; have := flatSlot_ge_three_bank w slotWords 0; omega
      · left; exact h2
      · right; omega
    rw [writeWords_out _ dstBank _ a (by simp only [List.length_cons, packBits_length hw0]; rcases hNotDst with h | h <;> [left; right] <;> omega),
      writeWords_out _ (flatSlot w slotWords 0) _ a (by simpa [packBits_length hw0] using hNotS0),
      hmemQ]
  · rw [hLenEqG]
    have hEq : unpackWords w c_br.data.mem (flatSlot w slotWords 0) (BitCodec.encode gq).length =
        unpackWords w (writeWords c_q.data.mem (flatSlot w slotWords 0) (packBits w (BitCodec.encode gq)))
          (flatSlot w slotWords 0) (BitCodec.encode gq).length := by
      refine unpackWords_congr w (flatSlot w slotWords 0) (BitCodec.encode gq).length fun j hj => ?_
      rw [hmemBr]
      refine writeWords_out _ dstBank _ _ (Or.inr ?_)
      have := flatSlot_ge_three_bank w slotWords 0
      simp only [List.length_cons, packBits_length hw0]; omega
    rw [hEq]; exact unpackWords_writeWords_packBits hw0 _ _ _
  · intro ci hci nF nP n10 n11 n12
    exact (hFrBr (flatCtrl ci hci) (by
      simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, flatCtrl_ne_sys,
        flatCtrl_ne_flatCtrl hci hFuelIdx nF, flatCtrl_ne_flatCtrl hci hPhIdx nP,
        flatCtrl_ne_flatCtrl hci (by decide) n10, flatCtrl_ne_flatCtrl hci (by decide) n11,
        flatCtrl_ne_flatCtrl hci (by decide) n12])).trans
      (hFrQ (flatCtrl ci hci) (by simp [flatCtrl_ne_sys]))
  · intro cls
    exact (hFrBr (capReg cls) (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, capReg_ne_sys, capReg_ne_fA, flatCtrl])).trans
      (hFrQ (capReg cls) (by simp [capReg_ne_sys]))
  · intro r₁ hr₁ i
    exact (hFrBr (embFlatR1 hr₁ i) (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, embFlatR1_ne_sys, embFlatR1_ne_flatCtrl])).trans
      (hFrQ (embFlatR1 hr₁ i) (by simp [embFlatR1_ne_sys]))
  · intro r₂ hr₂ i
    exact (hFrBr (embFlatR2 hr₂ i) (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, embFlatR2_ne_sys, embFlatR2_ne_flatCtrl])).trans
      (hFrQ (embFlatR2 hr₂ i) (by simp [embFlatR2_ne_sys]))
  · intro j
    exact (hFrBr (fAAdv j) (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, fAAdv_ne_sysReg,
      (flatCtrl_ne_fAAdv _ _ j).symm])).trans
      (hFrQ (fAAdv j) (by simp [fAAdv_ne_sysReg]))
  · intro i
    exact (hFrBr (fR i) (by simp [fcAdvSaveOut, fcAdvSaveRet, fcAdvSaveQLen, flatCtrl,
      (sysReg_ne_fR _ _ _).symm, fR_ne_fA])).trans
      (hFrQ (fR i) (by simp [(sysReg_ne_fR _ _ _).symm]))

/-- Executes `flatAdvQRetCode_exec_at` + `binTreeAux_exec`, returning the resumed adversary state
`c_next` at `advBasePC + (c_A.pc + 1)` with `c_A'`'s registers & memory updated and clean frames for
all non-sys/non-`fAAdv outLen` registers and memory `≥ advEnd`! -/
theorem flatAdvQRet_disp_exec {ιG ιOut : Type}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {r_A w slotWords maxTime advBasePC advQRetPC advEnd : ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    (G_geom : BankGeom w slotWords)
    (hAdvEnd : advEnd ≤ 3 * bankSz w)
    (hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hProgQR : ProgAt p advQRetPC (flatAdvQRetCode w slotWords advQRetPC (advDispBasePC advBasePC p_A)))
    (hDispAdvProg : ProgAt p (advDispBasePC advBasePC p_A)
      (binTreeAux regRetIdx regTmp1 regSrcB (advDispFuel (advQuerySitesAux 0 p_A).length) 0
        (advDispBasePC advBasePC p_A) (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))))
    {c_A : RAMCfg r_A} {ptr len outR outLen : Fin r_A} {k : ℕ}
    {gq : G.Domain} {ans : G.Range gq} {respBits : List Bool}
    {c_ex : RAMCfg (linkRegs rChain (flatRShift + r_A))}
    (hFitsA : RAMDataFits w c_A.data)
    (hkSite : k < (advQuerySitesAux 0 p_A).length)
    (hSiteEq : (advQuerySitesAux 0 p_A)[k]'hkSite = (c_A.pc, ptr, len, outR, outLen))
    (hPairEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q') = BitCodec.encode gq ++ respBits)
    (hFitBits : Fits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')).length)
    (hOutIco : ∀ a ∈ Finset.Ico (c_A.data.regs outR)
      (c_A.data.regs outR + (packBits w (BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q'))).length),
      a < advEnd)
    (hPosQ : 0 < (BitCodec.encode gq).length)
    (hGEx : GlobalStateInv w c_ex) (hpcEx : c_ex.pc = advQRetPC)
    (hSO_ex : c_ex.data.regs fcAdvSaveOut = c_A.data.regs outR)
    (hSR_ex : c_ex.data.regs fcAdvSaveRet = k)
    (hSL_ex : c_ex.data.regs fcAdvSaveQLen = (BitCodec.encode gq).length)
    (hALEx : c_ex.data.regs regALen = respBits.length)
    (hQLenSlot : wordsFor w (BitCodec.encode gq).length ≤ slotWords)
    (hAPGeEx : advEnd ≤ c_ex.data.regs regAPtr)
    (hAPEndEx : c_ex.data.regs regAPtr + wordsFor w respBits.length ≤ 4 * bankSz w)
    (hSlot0Ex : unpackWords w c_ex.data.mem (flatSlot w slotWords 0) (BitCodec.encode gq).length =
      BitCodec.encode gq)
    (hRespEx : unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) respBits.length = respBits)
    (hAdvRegsEx : ∀ j : Fin r_A, c_ex.data.regs (fAAdv j) = c_A.data.regs j)
    (hMemAdvEx : ∀ u < advEnd, c_ex.data.mem u = c_A.data.mem u)
    (hTime : c_ex.time + (21 * ((BitCodec.encode gq).length + respBits.length) + 12) +
      (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) ≤ maxTime) :
    let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
    let ws := packBits w bits
    let c_A' : RAMCfg r_A :=
      { pc := c_A.pc + 1
        data := ⟨Function.update c_A.data.regs outLen bits.length,
                 writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
        time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
        queries := c_A.queries + 1
        touched := c_A.touched ∪
          Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
          Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
    ∃ c_next : RAMCfg (linkRegs rChain (flatRShift + r_A)),
      ramExec (spec := spec_out) w p maxTime c_ex = ramExec (spec := spec_out) w p maxTime c_next ∧
      RAMDataFits w c_A'.data ∧
      GlobalStateInv w c_next ∧
      c_next.pc = advBasePC + c_A'.pc ∧
      (∀ j : Fin r_A, c_next.data.regs (fAAdv j) = c_A'.data.regs j) ∧
      (∀ u < advEnd, c_next.data.mem u = c_A'.data.mem u) ∧
      (∀ a, advEnd ≤ a → c_next.data.mem a = c_ex.data.mem a) ∧
      (∀ rg, rg ∉ ([regOutPtr, regOutLen, regStage, regALen, regAOut, regSrcB,
        regCur, regTmp1, regTmp2, regTmp3, regRetIdx, fAAdv outLen] : List _) →
        c_next.data.regs rg = c_ex.data.regs rg) ∧
      c_next.queries = c_ex.queries ∧
      c_next.time ≤ c_ex.time + (21 * ((BitCodec.encode gq).length + respBits.length) + 12) +
        (2 * advDispFuel (advQuerySitesAux 0 p_A).length + 2) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
  let ws := packBits w bits
  let c_A' : RAMCfg r_A :=
    { pc := c_A.pc + 1
      data := ⟨Function.update c_A.data.regs outLen bits.length,
               writeWords c_A.data.mem (c_A.data.regs outR) ws⟩
      time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + ws.length
      queries := c_A.queries + 1
      touched := c_A.touched ∪
        Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
        Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + ws.length) }
  have hLenPair : bits.length = (BitCodec.encode gq).length + respBits.length := by
    dsimp only [bits]; rw [hPairEnc, List.length_append]
  have hWsLen : ws.length = wordsFor w ((BitCodec.encode gq).length + respBits.length) := by
    dsimp only [ws]; rw [packBits_length hw0, hLenPair]
  have hOutEnd : c_A.data.regs outR + wordsFor w ((BitCodec.encode gq).length + respBits.length) ≤ advEnd := by
    have hWPos : 1 ≤ wordsFor w ((BitCodec.encode gq).length + respBits.length) := by
      cases hL : (BitCodec.encode gq).length + respBits.length with
      | zero => omega
      | succ m => rw [wordsFor_succ hw0]; exact Nat.succ_pos _
    have hLast := hOutIco (c_A.data.regs outR + ws.length - 1)
      (Finset.mem_Ico.2 ⟨by rw [hWsLen]; omega, by rw [hWsLen]; omega⟩)
    rw [hWsLen] at hLast; omega
  obtain ⟨c_qr, eQR, hGQR, hpcQR, hSBQR, hRTQR, hmemQR, hqQR, htQR, hFrQR⟩ :=
    flatAdvQRetCode_exec_at (spec := spec_out) (maxTime := maxTime) G_geom hAdvEnd hProgQR
      c_ex hGEx hpcEx
      (by rw [hSL_ex]; exact hQLenSlot)
      hAPGeEx (by rw [hALEx]; exact hAPEndEx)
      (by rw [hSO_ex, hSL_ex, hALEx]; exact hOutEnd)
      (by rw [hSL_ex, hALEx, ← hLenPair]; exact hFitBits)
      (by rw [hSL_ex, hALEx]; omega)
  rw [hSL_ex, hALEx, hSlot0Ex, hRespEx, ← hPairEnc] at hSBQR hmemQR
  rw [hSO_ex] at hmemQR
  rw [hSR_ex] at hRTQR
  have hLeafK : (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))[k]'(by
      simp [advDispLeaves, hkSite]) = (fAAdv outLen, advBasePC + c_A.pc + 1) := by
    simp [advDispLeaves, List.getElem_map, hSiteEq]
  obtain ⟨c_next, eDisp, hpcN, hmemN, hqN, htcN, htN, hOLN, hFrN⟩ :=
    binTreeAux_exec (spec := spec_out) (w := w) (maxTime := maxTime)
      regRetIdx regTmp1 regSrcB (sysReg_ne (by decide)) (sysReg_ne (by decide))
      (advDispFuel (advQuerySitesAux 0 p_A).length) 0
      (advDispBasePC advBasePC p_A)
      (advDispLeaves (fAAdv (r_A := r_A)) advBasePC (advQuerySitesAux 0 p_A))
      k (by simp [advDispLeaves, hkSite])
      (by simp [advDispLeaves]; exact le_two_pow_advDispFuel _)
      (by unfold Fits; simp only [advDispLeaves, List.length_map, Nat.zero_add]; exact hASitesFit)
      hDispAdvProg c_qr hpcQR (by simpa using hRTQR)
      (by rw [hSL_ex, hALEx] at htQR; omega)
  rw [hLeafK] at hpcN hOLN hFrN; dsimp only at hpcN hOLN hFrN
  have hFitsA' : RAMDataFits w c_A'.data :=
    ⟨fun j => by
      by_cases hj : j = outLen
      · subst hj; simp [c_A', bits]; exact hFitBits
      · simp [c_A', hj, hFitsA.1 j],
     writeWords_packBits_lt hFitsA.2 _ _⟩
  have hGN : GlobalStateInv w c_next :=
    { hZero := (hFrN regZero (sysReg_ne (by decide)) (fAAdv_ne_sysReg outLen 0 (by decide)).symm).trans hGQR.hZero
      hOne := (hFrN regOne (sysReg_ne (by decide)) (fAAdv_ne_sysReg outLen 1 (by decide)).symm).trans hGQR.hOne
      hW := (hFrN regW (sysReg_ne (by decide)) (fAAdv_ne_sysReg outLen 2 (by decide)).symm).trans hGQR.hW
      hMemFits := fun a => by rw [hmemN]; exact hGQR.hMemFits a
      hTouched := fun a ha => by rw [htcN] at ha; exact hGQR.hTouched a ha
      hCapsFit := fun cls => by
        rw [hFrN (capReg cls) (capReg_ne_sys cls (by decide) (by decide) (by decide) (by decide))
          (fAAdv_ne_capReg outLen cls).symm]
        exact hGQR.hCapsFit cls }
  refine ⟨c_next, eQR.trans eDisp, hFitsA', hGN, by dsimp [c_A']; omega, ?_, ?_, ?_, ?_,
    hqN.trans hqQR, by rw [hSL_ex, hALEx] at htQR; omega⟩
  · intro j
    by_cases hj : j = outLen
    · subst hj; simpa [c_A', bits] using hOLN.trans hSBQR
    · simp only [Function.update_of_ne hj]
      exact (hFrN (fAAdv j) (fAAdv_ne_sysReg j 16 (by decide)) (fAAdv_injective.ne hj)).trans
        ((hFrQR (fAAdv j) (by simp [fAAdv_ne_sysReg])).trans (hAdvRegsEx j))
  · intro u hu
    rw [hmemN, hmemQR]
    by_cases hIn : c_A.data.regs outR ≤ u ∧ u < c_A.data.regs outR + ws.length
    · have hj : u - c_A.data.regs outR < ws.length := by omega
      have h1 := writeWords_in c_ex.data.mem (c_A.data.regs outR) ws (u - c_A.data.regs outR) hj
      have h2 := writeWords_in c_A.data.mem (c_A.data.regs outR) ws (u - c_A.data.regs outR) hj
      simpa [c_A', show c_A.data.regs outR + (u - c_A.data.regs outR) = u by omega] using h1.trans h2.symm
    · dsimp only [c_A']
      rw [writeWords_out c_ex.data.mem (c_A.data.regs outR) ws u (by omega),
        writeWords_out c_A.data.mem (c_A.data.regs outR) ws u (by omega)]
      exact hMemAdvEx u hu
  · intro a ha
    rw [hmemN, hmemQR]
    refine writeWords_out _ (c_A.data.regs outR) _ a (Or.inr ?_)
    rw [packBits_length hw0, hLenPair]; omega
  · intro rg hrg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    rcases hrg with ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩
    exact (hFrN rg n8 n12).trans (hFrQR rg (by simp [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11]))

/-! ## §4. Master Generic Adversary Loop Induction Combinator (`flatAdvLoop_exec_gen`) -/

/-- Master induction combinator for all flat Bank-`0..3` adversary loops (`flatModelAdvPreLoop_exec`,
`flatModelAdvPostLoop_exec`, `flatCliAdvLoop1_exec`, `flatCliAdvLoop2_exec`).
Completely discharges `fuelA = 0`, `detStep`, and `randStep`, and pre-unpacks `haltSite` and
`querySite` (including `ramCanonQueriesAt_at_query`, `RAMKindBudgetAt`, `hExecQ`, `hGQ`, `hSrcEndQ`). -/
theorem flatAdvLoop_exec_gen {ιG ιOut : Type}
    {G : OracleSpec ιG} {spec_out : OracleSpec ιOut}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {clsP : Fin 4 → spec_out.Domain → Bool}
    {r_A K w slotWords T_A Q_A Sp_A n_A maxTime advBasePC advQBridgePC advHaltPC faultPC
      advLim : ℕ}
    {ans_A : G.Domain → ℕ}
    {p : RAMProgram (linkRegs rChain (flatRShift + r_A))} {p_A : RAMProgram r_A}
    {kindOf : G.Domain → Fin K}
    {σ β : Type}
    (G_geom : BankGeom w slotWords)
    (hAdvLim : advLim ≤ 15 * bankSz w)
    (hLawG : LawfulBitCodec G.Domain)
    (hASitesFit : (advQuerySitesAux 0 p_A).length < 2 ^ w)
    (hGameQPos : ∀ gq : G.Domain, 0 < (BitCodec.encode gq).length)
    (hProgAdv : ProgAt p advBasePC
      (compileAdvUnit (fAAdv (r_A := r_A)) regAPtr regALen regAOut regRetIdx regTmp1 regSrcB
        advBasePC advQBridgePC advHaltPC faultPC p_A))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain (flatRShift + r_A))) → β → Prop)
    (ExtraInv : σ → (Fin K → ℕ) → ℕ → ℕ → RAMCfg r_A →
      RAMCfg (linkRegs rChain (flatRShift + r_A)) → Prop)
    (RHS : ℕ → RAMCfg r_A → σ → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hDetBudget : ∀ {s rem cap0 cap1 c_A c_L} {c_A' : RAMCfg r_A},
      ExtraInv s rem cap0 cap1 c_A c_L →
      c_A'.time ≤ T_A → c_A.time ≤ c_A'.time → c_A'.queries = c_A.queries →
      c_L.time + (c_A'.time - c_A.time) ≤ maxTime)
    (hRandBudget : ∀ {s rem cap0 cap1 c_A c_L},
      ExtraInv s rem cap0 cap1 c_A c_L →
      c_A.time < T_A → c_L.time + 1 ≤ maxTime)
    (hHaltBudget : ∀ {s rem cap0 cap1 c_A c_L},
      ExtraInv s rem cap0 cap1 c_A c_L → c_L.time + 4 ≤ maxTime)
    (hQueryBudget : ∀ {s rem cap0 cap1 c_A c_L},
      ExtraInv s rem cap0 cap1 c_A c_L → c_L.time + 6 ≤ maxTime)
    (hExtraStep : ∀ {s rem cap0 cap1 c_A c_L} {c_A' : RAMCfg r_A}
      {c_L' : RAMCfg (linkRegs rChain (flatRShift + r_A))},
      ExtraInv s rem cap0 cap1 c_A c_L →
      c_A.time ≤ c_A'.time → c_A'.time ≤ T_A → c_A'.queries = c_A.queries →
      (∀ rg, (∀ j : Fin r_A, rg ≠ fAAdv j) → c_L'.data.regs rg = c_L.data.regs rg) →
      (∀ a, advLim ≤ a → c_L'.data.mem a = c_L.data.mem a) →
      c_L'.queries = c_L.queries →
      c_L'.time ≤ c_L.time + (c_A'.time - c_A.time) →
      ExtraInv s rem cap0 cap1 c_A' c_L')
    (hRHS_det : ∀ {f : ℕ} {c_A c_A' : RAMCfg r_A} {s : σ},
      (∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol)) →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.next c_A') →
      RHS (f + 1) c_A s = RHS f c_A' s)
    (hRHS_rand : ∀ {f : ℕ} {c_A : RAMCfg r_A} {s : σ} {bnd : ℕ} {c_A_next : Fin (bnd + 1) → RAMCfg r_A} {d rs : Fin r_A},
      p_A[c_A.pc]? = some (.rand d rs) →
      bnd = c_A.data.regs rs →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A =
        ((OracleSpec.query (spec := unifSpec + G) (.inl bnd) :
          OracleComp (unifSpec + G) (Fin (bnd + 1))) >>= fun v => pure (.next (c_A_next v))) →
      RHS (f + 1) c_A s =
        ((OracleSpec.query (spec := unifSpec + specAnsAt spec_out ansOut) (.inl bnd) :
          OracleComp (unifSpec + specAnsAt spec_out ansOut) (Fin (bnd + 1))) >>=
          fun v => RHS f (c_A_next v) s))
    (hOnHalt : ∀ (f : ℕ) (s : σ) (rem : Fin K → ℕ) (cap0 cap1 : ℕ)
      (c_A : RAMCfg r_A) (c_L c_h : RAMCfg (linkRegs rChain (flatRShift + r_A)))
      (ptr len : Fin r_A) (outBits : List Bool) (c_A' : RAMCfg r_A),
      RAMDataFits w c_A.data →
      ExtraInv s rem cap0 cap1 c_A c_L →
      GlobalStateInv w c_L → GlobalStateInv w c_h →
      c_A.time ≤ T_A → c_A.queries ≤ Q_A →
      p_A[c_A.pc]? = some (.halt ptr len) →
      ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A = pure (.halt outBits c_A') →
      outBits = unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) →
      unpackWords w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = outBits →
      c_h.pc = advHaltPC →
      c_h.data.mem = c_L.data.mem →
      c_h.queries = c_L.queries →
      c_h.time ≤ c_L.time + 4 →
      c_h.data.regs regAPtr = c_A.data.regs ptr →
      c_h.data.regs regALen = c_A.data.regs len →
      c_h.data.regs regAPtr < 15 * bankSz w →
      (∀ rg, rg ∉ ([regAPtr, regALen] : List _) →
        c_h.data.regs rg = c_L.data.regs rg) →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < advLim, c_L.data.mem u = c_A.data.mem u) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_h))
        (RHS (f + 1) c_A s))
    (hOnQuery : ∀ (f : ℕ),
      (∀ (s : σ) (rem : Fin K → ℕ) (cap0 cap1 : ℕ) (c_A : RAMCfg r_A)
        (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))),
        RAMDataFits w c_A.data →
        ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advLim)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) f c_A →
        ramCanonQueriesWhere G w
          (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          p_A T_A ans_A f c_A →
        RAMKindBudgetAt G w p_A T_A ans_A kindOf f rem c_A →
        GlobalStateInv w c_L →
        c_L.pc = advBasePC + c_A.pc →
        (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
        (∀ u < advLim, c_L.data.mem u = c_A.data.mem u) →
        ExtraInv s rem cap0 cap1 c_A c_L →
        CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
          (RHS f c_A s)) →
      ∀ (s : σ) (rem : Fin K → ℕ) (cap0 cap1 : ℕ)
      (c_A : RAMCfg r_A) (c_L c_q : RAMCfg (linkRegs rChain (flatRShift + r_A)))
      (ptr len outR outLen : Fin r_A) (k : ℕ) (gq : G.Domain) (remQ : List Bool),
      RAMDataFits w c_A.data →
      ExtraInv s rem cap0 cap1 c_A c_L →
      GlobalStateInv w c_L → GlobalStateInv w c_q →
      c_A.time ≤ T_A → c_A.queries ≤ Q_A →
      p_A[c_A.pc]? = some (.query ptr len outR outLen) →
      (∃ hk : k < (advQuerySitesAux 0 p_A).length,
        (advQuerySitesAux 0 p_A)[k]'hk = (c_A.pc, ptr, len, outR, outLen)) →
      c_A.queries + 1 ≤ Q_A →
      c_A.time + 1 + wordsFor w (c_A.data.regs len) ≤ T_A →
      Fits w (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) →
      (∀ a ∈ Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)),
        a < advLim) →
      unpackWords w c_L.data.mem (c_A.data.regs ptr) (c_A.data.regs len) =
        unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) →
      BitCodec.decode (α := G.Domain)
        (unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)) = some (gq, remQ) →
      c_A.data.regs len ≤ n_A →
      unpackWords w c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len) = BitCodec.encode gq →
      c_A.data.regs len = (BitCodec.encode gq).length →
      0 < rem (kindOf gq) →
      c_A.data.regs ptr + wordsFor w (c_A.data.regs len) ≤ advLim →
      (∀ ans : G.Range gq, ShortAnsAt G ans_A gq ans →
        let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
        let wsB := packBits w bits
        let c_A' : RAMCfg r_A :=
          { pc := c_A.pc + 1
            data := ⟨Function.update c_A.data.regs outLen bits.length,
                     writeWords c_A.data.mem (c_A.data.regs outR) wsB⟩
            time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wsB.length
            queries := c_A.queries + 1
            touched := c_A.touched ∪
              Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
              Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wsB.length) }
        Fits w bits.length ∧ Fits w (c_A.data.regs outR + wsB.length) ∧ c_A'.time ≤ T_A ∧
        (∀ a ∈ Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wsB.length), a < advLim) ∧
        ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advLim)
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) f c_A' ∧
        ramCanonQueriesWhere G w
          (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
          p_A T_A ans_A f c_A' ∧
        RAMKindBudgetAt G w p_A T_A ans_A kindOf f
          (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c_A') →
      c_q.pc = advQBridgePC →
      c_q.data.mem = c_L.data.mem →
      c_q.queries = c_L.queries →
      c_q.time ≤ c_L.time + 6 →
      c_q.data.regs regAPtr = c_A.data.regs ptr →
      c_q.data.regs regALen = c_A.data.regs len →
      c_q.data.regs regAOut = c_A.data.regs outR →
      c_q.data.regs regRetIdx = k →
      (∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx] : List _) →
        c_q.data.regs rg = c_L.data.regs rg) →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < advLim, c_L.data.mem u = c_A.data.mem u) →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_q))
        (RHS (f + 1) c_A s)) :
    ∀ (fuelA : ℕ) (s : σ) (rem : Fin K → ℕ) (cap0 cap1 : ℕ)
      (c_A : RAMCfg r_A) (c_L : RAMCfg (linkRegs rChain (flatRShift + r_A))),
      RAMDataFits w c_A.data →
      ramRunHaltsAt G w p_A T_A Q_A Sp_A ans_A (fun s => ∀ a ∈ s, a < advLim)
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuelA c_A →
      ramCanonQueriesWhere G w
        (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
        p_A T_A ans_A fuelA c_A →
      RAMKindBudgetAt G w p_A T_A ans_A kindOf fuelA rem c_A →
      GlobalStateInv w c_L →
      c_L.pc = advBasePC + c_A.pc →
      (∀ j : Fin r_A, c_L.data.regs (fAAdv j) = c_A.data.regs j) →
      (∀ u < advLim, c_L.data.mem u = c_A.data.mem u) →
      ExtraInv s rem cap0 cap1 c_A c_L →
      CoupPureQB (liftPred (clsP 0)) (liftPred (clsP 1)) Rel_final cap0 cap1
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_L))
        (RHS fuelA c_A s) := by
  have hw0 : 0 < w := by have := G_geom.hw_lo; omega
  intro fuelA
  induction fuelA with
  | zero => intro _ _ _ _ _ _ _ hH; exact False.elim hH
  | succ f ih =>
      intro s rem cap0 cap1 c_A c_L hFitsA hHaltsA hCanonA hKindA hGL hpcL hAdvRegs hMem0 hExtra
      have hTA : c_A.time ≤ T_A := hHaltsA.1
      have hQA : c_A.queries ≤ Q_A := hHaltsA.2.1
      have hOut := adv_step_classify_at G spec_out (maxTime_L := maxTime) (fAAdv (r_A := r_A)) fAAdv_injective
        regAPtr regALen regAOut regRetIdx regTmp1 regSrcB advSysNodup fAAdv_not_mem_advSys
        hProgAdv hHaltsA hpcL hAdvRegs hMem0
      cases hOut with
      | detStep c_A' hSW hH' htA' hqA' hExecL =>
          have hNoQ := not_query_of_ramStepWithin_pure_fl hSW
          have hFitsA' := ramDataFits_of_stepWithin_next_fl hFitsA (by rw [hSW]; exact Set.mem_singleton _)
          have hTA' : c_A'.time ≤ T_A := by cases f with | zero => exact False.elim hH' | succ _ => exact hH'.1
          obtain ⟨c_L', eL, hpcL', hAdv', hFrL', hMem0', hMemOut', htL', hqL', htcL'⟩ :=
            hExecL (by have := hDetBudget hExtra hTA' (by omega) hqA'; omega)
          have hCanonA' : ramCanonQueriesWhere G w
              (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
              p_A T_A ans_A f c_A' :=
            hCanonA.2 (.next c_A') (by rw [hSW]; simp [supportAnsAt])
          have hKindA' : RAMKindBudgetAt G w p_A T_A ans_A kindOf f rem c_A' := by
            unfold RAMKindBudgetAt at hKindA
            split at hKindA
            · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
            · exact hKindA c_A' (by rw [hSW]; exact Set.mem_singleton _)
          have hGL' := globalStateInv_of_advDetStep hAdvLim hGL hFitsA' hFrL' hMem0' hMemOut' htcL'
          rw [eL, hRHS_det hNoQ hSW]
          exact ih s rem cap0 cap1 c_A' c_L' hFitsA' hH' hCanonA' hKindA' hGL' hpcL' hAdv' hMem0'
            (hExtraStep hExtra (by omega) hTA' hqA' hFrL' hMemOut' hqL' (by omega))
      | randStep d rs c_A_next hpR hBnd hSW hH_next htq_next hExecL =>
          have hNoQ : ∀ ptr len o ol, p_A[c_A.pc]? ≠ some (.query ptr len o ol) := by
            intro ptr len o ol hpQ; rw [hpR] at hpQ; cases hpQ
          have hTA_lt : c_A.time < T_A := by
            have h0 : Fin (c_A.data.regs rs + 1) := ⟨0, Nat.succ_pos _⟩
            have hTAv : (c_A_next h0).time ≤ T_A := by
              cases f with | zero => exact False.elim (hH_next h0) | succ _ => exact (hH_next h0).1
            have := (htq_next h0).1; omega
          obtain ⟨c_L_next, eL, hNextL⟩ := hExecL (hRandBudget hExtra hTA_lt)
          rw [eL, hRHS_rand hpR rfl hSW, simulateQ_bind]
          simp only [restrictAnsAt, simulateQ_spec_query]
          refine CoupPureQB.query_inl (c_A.data.regs rs) (by simp [liftPred]) (by simp [liftPred]) _ _ fun v => ?_
          obtain ⟨hpcV, hAdvV, hFrV, hMemV, htV, hqV, htcV⟩ := hNextL v
          have hMemSupV : RAMStep.next (c_A_next v) ∈
              support (ramStepWithin (spec := G) w RAMMacros.none T_A p_A c_A) := by
            rw [hSW]; exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, by simp⟩
          have hMemEqV := mem_eq_of_rand_stepWithin_fl hpR hMemSupV
          have hFitsAV := ramDataFits_of_stepWithin_next_fl hFitsA hMemSupV
          have hTAv : (c_A_next v).time ≤ T_A := by
            cases f with | zero => exact False.elim (hH_next v) | succ _ => exact (hH_next v).1
          have hCanonAV : ramCanonQueriesWhere G w
              (fun rawLen bs => rawLen ≤ n_A ∧ ∃ q : G.Domain, bs = BitCodec.encode q)
              p_A T_A ans_A f (c_A_next v) :=
            hCanonA.2 (.next (c_A_next v)) (by
              rw [hSW]; unfold supportAnsAt; rw [simulateQ_bind]
              exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp [restrictAnsAt], by simp⟩)
          have hKindAV : RAMKindBudgetAt G w p_A T_A ans_A kindOf f rem (c_A_next v) := by
            unfold RAMKindBudgetAt at hKindA
            split at hKindA
            · rename_i ptr len o ol hpQ; exact absurd hpQ (hNoQ ptr len o ol)
            · exact hKindA (c_A_next v) hMemSupV
          have hGLV := globalStateInv_of_advRandStep hGL hFrV hMemV htcV
          have hTQ := htq_next v
          exact ih s rem cap0 cap1 (c_A_next v) (c_L_next v) hFitsAV (hH_next v) hCanonAV hKindAV
            hGLV hpcV hAdvV (fun u hu => by rw [hMemV, hMemEqV]; exact hMem0 u hu)
            (hExtraStep hExtra (by omega) hTAv hTQ.2 hFrV (fun a _ => by rw [hMemV]) hqV (by omega))
      | haltSite ptr len outBits c_A' hpH hSW hOutEq hUnpL hPreT hFitH hIcoH hPostH hExecH =>
          obtain ⟨c_h, eH, hpcH, hmemH, hqH, htcH, htH, hAPH, hALH, hFrH⟩ :=
            hExecH (hHaltBudget hExtra)
          have hGH := globalStateInv_of_advStub hGL
            (fun rg hrg => hFrH rg (by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg ⊢
              exact ⟨hrg.1, hrg.2.1⟩))
            hmemH htcH
          have hAPtrLt := advHalt_aptr_lt hw0 hAdvLim hAPH hOutEq hIcoH hPostH
          have hUnpEq : unpackWords w c_h.data.mem (c_h.data.regs regAPtr) (c_h.data.regs regALen) = outBits := by
            rw [hmemH, hAPH, hALH]; exact hUnpL
          rw [eH]
          exact hOnHalt f s rem cap0 cap1 c_A c_L c_h ptr len outBits c_A'
            hFitsA hExtra hGL hGH hTA hQA hpH hSW hOutEq hUnpEq hpcH hmemH hqH htH
            hAPH hALH hAPtrLt hFrH hAdvRegs hMem0
      | querySite ptr len outR outLen k gq remQ hpQ hSiteEx hQA1 hPreT hFitQ hIcoQ hUnpLQ hDecQ
          hAnsA hExecQ =>
          obtain ⟨hkSite, hSiteEq⟩ := hSiteEx
          obtain ⟨hLenLeA, hUnpEqG, _, hCanonNext⟩ :=
            ramCanonQueriesAt_at_query hLawG hCanonA hpQ hPreT hFitQ hDecQ
          have hKindStep : 0 < rem (kindOf gq) ∧
              ∀ ans : G.Range gq, ShortAnsAt G ans_A gq ans →
                let bits := BitCodec.encode (⟨gq, ans⟩ : Σ q', G.Range q')
                let wsB := packBits w bits
                let c_A' : RAMCfg r_A :=
                  { pc := c_A.pc + 1
                    data := ⟨Function.update c_A.data.regs outLen bits.length,
                             writeWords c_A.data.mem (c_A.data.regs outR) wsB⟩
                    time := c_A.time + 1 + wordsFor w (c_A.data.regs len) + wsB.length
                    queries := c_A.queries + 1
                    touched := c_A.touched ∪
                      Finset.Ico (c_A.data.regs ptr) (c_A.data.regs ptr + wordsFor w (c_A.data.regs len)) ∪
                      Finset.Ico (c_A.data.regs outR) (c_A.data.regs outR + wsB.length) }
                Fits w bits.length → Fits w (c_A.data.regs outR + wsB.length) → c_A'.time ≤ T_A →
                RAMKindBudgetAt G w p_A T_A ans_A kindOf f
                  (Function.update rem (kindOf gq) (rem (kindOf gq) - 1)) c_A' := by
            unfold RAMKindBudgetAt at hKindA
            simp only [hpQ, hPreT, hFitQ, hDecQ, ↓reduceIte] at hKindA
            exact hKindA
          obtain ⟨hRemPos, hKindNext⟩ := hKindStep
          have hLenEqG : c_A.data.regs len = (BitCodec.encode gq).length := by
            have h1 := unpackWords_length hw0 c_A.data.mem (c_A.data.regs ptr) (c_A.data.regs len)
            rw [hUnpEqG] at h1; exact h1.symm
          have hSrcEndQ : c_A.data.regs ptr + wordsFor w (c_A.data.regs len) ≤ advLim := by
            have hLenPos : 0 < c_A.data.regs len := by rw [hLenEqG]; exact hGameQPos gq
            have hWPos : 0 < wordsFor w (c_A.data.regs len) := by
              unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
            have hLast := hIcoQ (c_A.data.regs ptr + wordsFor w (c_A.data.regs len) - 1)
              (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            omega
          have hFitK : Fits w k := by unfold Fits; exact lt_trans hkSite hASitesFit
          obtain ⟨c_q, eQStub, hpcQ, hmemQ, hqQ, htcQ, htQ, hAPQ, hALQ, hAOQ, hRTQ, hFrQ⟩ :=
            hExecQ hFitK (hQueryBudget hExtra)
          have hGQ := globalStateInv_of_advStub hGL hFrQ hmemQ htcQ
          rw [eQStub]
          exact hOnQuery f ih s rem cap0 cap1 c_A c_L c_q ptr len outR outLen k gq remQ
            hFitsA hExtra hGL hGQ hTA hQA hpQ ⟨hkSite, hSiteEq⟩ hQA1 hPreT hFitQ hIcoQ hUnpLQ
            hDecQ hLenLeA hUnpEqG hLenEqG hRemPos hSrcEndQ
            (fun ans hSh => by
              obtain ⟨hF1, hF2, hTA', hOutIco, hH'⟩ := hAnsA ans hSh
              exact ⟨hF1, hF2, hTA', hOutIco, hH', hCanonNext ans hSh hF1 hF2 hTA',
                hKindNext ans hSh hF1 hF2 hTA'⟩)
            hpcQ hmemQ hqQ htQ hAPQ hALQ hAOQ hRTQ hFrQ hAdvRegs hMem0

end Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkAdvLoop
